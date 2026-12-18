import Lean
import Cateye.Relationships

open Lean Meta Elab Command

namespace Cateye

private def obj (xs : List (String × Json)) : Json := Json.mkObj xs
private def str (s : String) : Json := toJson s
private def pretty (e : Expr) : MetaM String := return (← ppExpr e).pretty

private def refs (e : Expr) : Array Name :=
  e.foldConsts #[] fun n ns => ns.push n

/-- Follow definition and theorem bodies, including imported declarations. -/
private partial def visitSorry (n : Name) (path : Array Name) :
    StateT NameSet MetaM (Array (Array Name)) := do
  if n == ``sorryAx then return #[path.push n]
  if (← get).contains n then return #[]
  modify (·.insert n)
  let some ci := (← getEnv).find? n | return #[]
  let dependencies := refs ci.type ++ ((ci.value? true).map refs).getD #[]
  let mut result := #[]
  for dep in dependencies do
    result := result ++ (← visitSorry dep (path.push n))
  return result

private def sorryPaths (n : Name) : MetaM (Array (Array Name)) :=
  do
    unless (← collectAxioms n).contains ``sorryAx do return #[]
    let paths ← (visitSorry n #[]).run' {}
    if paths.isEmpty then
      return #[#[n, Name.mkSimple "… (imported dependency)", ``sorryAx]]
    return paths

private def location (n : Name) : MetaM Json := do
  let r ← findDeclarationRanges? n
  return obj [("module", str ((← findModuleOf? n).getD (← getEnv).mainModule |>.toString)),
    ("line", toJson (r.map (·.range.pos.line))),
    ("column", toJson (r.map (·.range.pos.column)))]

/-- Preserve source text using Lean's declaration ranges; never reconstruct source from a type. -/
private def sourceCode (n : Name) : MetaM Json := do
  try
    let some ranges ← findDeclarationRanges? n | return .null
    let moduleName := (← findModuleOf? n).getD (← getEnv).mainModule
    let path ← findLean ((← IO.currentDir) :: (← getSrcSearchPath)) moduleName
    let content ← IO.FS.readFile path
    let file := FileMap.ofString content
    let code := String.Pos.Raw.extract content (file.ofPosition ranges.range.pos) (file.ofPosition ranges.range.endPos)
    return obj [("file", str path.toString), ("code", str code)]
  catch _ => return .null

private def describe (n : Name) : MetaM Json := do
  let ci ← getConstInfo n
  return obj [("name", str n.toString), ("latex", toJson (latexLabel? (← getEnv) n)), ("signature", str (← pretty ci.type)),
    ("location", ← location n), ("source", ← sourceCode n)]

private def equations (n : Name) : MetaM (Array Json) := do
  let mut result := #[]
  let eqns ← try Meta.getEqnsFor? n catch _ => pure none
  for eqn in eqns.getD #[] do
    let info ← getConstInfo eqn
    let (sourceCase, targetCase) ← forallTelescopeReducing info.type fun _ body => do
      let args := body.getAppArgs
      if body.getAppFn.constName? != some ``Eq || args.size != 3 then
        return (none, none)
      let lhs := args[1]!
      let rhs := args[2]!
      let source := lhs.getAppArgs.back?.bind (·.getAppFn.constName?)
      let target := rhs.getAppFn.constName?
      let env ← getEnv
      let ctor := fun name => name.filter fun n =>
        match env.find? n with | some (.ctorInfo _) => true | _ => false
      return (ctor source, ctor target)
    result := result.push (obj [("declaration", ← describe eqn),
      ("sourceCase", toJson (sourceCase.map Name.toString)),
      ("targetCase", toJson (targetCase.map Name.toString))])
  return result

/-- Constructor payloads, with named field types available for further navigation. -/
private def constructorDetails (n : Name) : MetaM (Json × Array Name) := do
  let info ← getConstInfoCtor n
  let description ← describe n
  forallTelescopeReducing info.type fun params _ => do
    let mut fields : Array Json := #[]
    let mut dependencies : Array Name := #[]
    for i in [info.numParams:params.size] do
      let binder ← params[i]!.fvarId!.getDecl
      let typeName := binder.type.getAppFn.constName?
      if let some name := typeName then
        if let some (.inductInfo _) := (← getEnv).find? name then
          unless dependencies.contains name do dependencies := dependencies.push name
      let label := if binder.userName.isAnonymous || binder.userName.isInternal then
        s!"argument {i - info.numParams + 1}" else binder.userName.toString
      fields := fields.push (obj [("id", str s!"{n}::field:{i - info.numParams}"),
        ("name", str label), ("signature", str (← pretty binder.type)),
        ("dependent", toJson ((params.extract info.numParams i).any fun p => binder.type.containsFVar p.fvarId!)),
        ("typeName", toJson (typeName.map Name.toString)), ("location", ← location n), ("source", ← sourceCode n)])
    return (description.setObjVal! "fields" (toJson fields), dependencies)

private def typeNode (n : Name) : MetaM (Json × Array Name) := do
  let ci ← getConstInfo n
  let mut cases := #[]
  let mut dependencies := #[]
  if let .inductInfo info := ci then
    for ctor in info.ctors do
      let (description, refs) ← constructorDetails ctor
      cases := cases.push description
      dependencies := dependencies ++ refs
  return (obj [("id", str n.toString), ("label", str n.toString),
    ("kind", str (if (getStructureInfo? (← getEnv) n).isSome then "structure" else "type")),
    ("closedType", toJson (ci.type.isSort && ci.type != mkSort .zero)),
    ("cases", toJson cases), ("declaration", ← describe n)], dependencies)

/-- Resolve a finite cone/cocone to the actual named types and functions in the
selected graph. Preserve those declarations while reducing its indexing functions. -/
private def limitParticipants (args : Array Expr) (nodeNames edgeNames : Array Name) :
    MetaM (Array Name × Array Name) := do
  unless args.size == 5 do throwError "Expected a closed finite-diagram witness"
  let some n ← getNatValue? args[0]! | throwError "Diagram object count must reduce to a natural number"
  let some m ← getNatValue? args[1]! | throwError "Diagram arrow count must reduce to a natural number"
  if n > 256 || m > 512 then throwError "Diagram exceeds the export limit of 256 objects / 512 arrows"
  let some apex := args[3]!.constName? | throwError "Apex must be a named type"
  let preserve := nodeNames ++ edgeNames
  let named := fun (value : Expr) => do
    let reduced ← withCanUnfoldPred (fun _ ci => pure (!preserve.contains ci.name)) <| whnf value
    let some name := reduced.constName? | throwError "Expected a named type or exported unary function, got {reduced}"
    return name
  let index := fun (bound i : Nat) => do
    let proof ← mkDecideProof (← mkLt (mkNatLit i) (mkNatLit bound))
    return mkApp3 (mkConst ``Fin.mk) (mkNatLit bound) (mkNatLit i) proof
  let objFn ← mkAppM ``FiniteDiagram.obj #[args[2]!]
  let mapFn ← mkAppM ``FiniteDiagram.map #[args[2]!]
  let mut objects := #[apex]
  let mut arrows := #[]
  for i in [:n] do
    let indexExpr ← index n i
    let object ← named (mkApp objFn indexExpr)
    unless objects.contains object do objects := objects.push object
    let leg ← named (mkApp args[4]! indexExpr)
    unless edgeNames.contains leg do throwError "Cone/cocone leg {leg} is not an exported unary function"
    unless arrows.contains leg do arrows := arrows.push leg
  for i in [:m] do
    let arrow ← named (mkApp mapFn (← index m i))
    unless edgeNames.contains arrow do throwError "Diagram map {arrow} is not an exported unary function"
    unless arrows.contains arrow do arrows := arrows.push arrow
  return (objects, arrows)

/-- Export unary functions between named types. Module selection is used for project discovery. -/
def exportGraph (scope : Name) (modules : Array Name := #[]) : MetaM Json := do
  let env ← getEnv
  let names ← (env.constants.toList.map Prod.fst).filterM fun n => do
    if n.isInternal then return false
    if modules.isEmpty then return scope.isPrefixOf n
    return (← findModuleOf? n).any modules.contains
  let names := names.toArray.qsort (fun a b => a.toString < b.toString)
  let mut nodes : Array Name := #[]
  let mut edges : Array Json := #[]
  let mut diagnostics : Array String := #[]
  let mut laws : Array Json := #[]
  let mut relationships : Array Json := #[]
  let mut limits : Array (Name × Expr) := #[]
  let mut edgeNames : Array Name := #[]
  for n in names do
    let ci ← getConstInfo n
    let head := ci.type.getAppFn.constName?
    if head == some ``IsLimit || head == some ``IsColimit then
      limits := limits.push (n, ci.type)
    let relation : Option (String × Nat) :=
      if head == some ``IsProduct then some ("product", 3)
      else if head == some ``IsCoproduct then some ("coproduct", 3)
      else if head == some ``IsIsomorphism then some ("isomorphism", 2)
      else if head == some ``IsLens then some ("lens", 2)
      else none
    if let some (kind, objectCount) := relation then
      let args := ci.type.getAppArgs
      if args.size == objectCount + 2 && args.all (fun e => e.constName?.isSome) then
        let gaps ← sorryPaths n
        relationships := relationships.push (obj [("id", str n.toString), ("kind", str kind),
          ("nodes", toJson (((args.extract 0 objectCount).map (fun e => e.constName!.toString)) ++
            (if kind == "lens" then #["Prod"] else #[]))),
          ("edges", toJson ((args.extract objectCount args.size).map (fun e => e.constName!.toString))),
          ("status", str (if gaps.isEmpty && !(ci matches .axiomInfo _) then "proved" else "unproven")),
          ("evidence", ← describe n), ("sorryPaths", toJson (gaps.map (·.map Name.toString)))])
      else
        diagnostics := diagnostics.push s!"Relationship {n}: expected closed named objects and maps"
    if let .inductInfo _ := ci then
      unless isClass env n || nodes.contains n do nodes := nodes.push n
    if (ci matches .thmInfo _) && (latexLabel? env n).isSome then
      let gaps ← sorryPaths n
      let mut supporting : Array Json := #[]
      for dependency in (ci.value? true).map refs |>.getD #[] do
        if dependency == n || dependency.isInternal then continue
        if let some (.thmInfo _) := env.find? dependency then
          supporting := supporting.push (← describe dependency)
      laws := laws.push (obj [("declaration", ← describe n), ("supporting", toJson supporting),
        ("status", str (if gaps.isEmpty then "checked" else "sorry")),
        ("sorryPaths", toJson (gaps.map (·.map Name.toString)))])
    if isClass env n then continue
    if isAuxRecursor env n || isNoConfusion env n || isMatcherCore env n then continue
    if let some (.inductInfo _) := env.find? n.getPrefix then
      unless env.isProjectionFn n do continue
    if !(ci matches .defnInfo _ | .thmInfo _ | .axiomInfo _) then continue
    -- Constructors and compiler helpers are not standalone morphisms.
    if n.toString.contains '.' && (n.getString! == "mk" || n.getString! == "rec") then continue
    let (newNodes, newEdges, notes) ← forallTelescopeReducing ci.type fun params result => do
      let mut nodes := #[]
      let mut edges := #[]
      let mut diagnostics := #[]
      let some target := result.getAppFn.constName? | return (nodes, edges, diagnostics)
      if isClass env target || !(ci matches .defnInfo _) || (← isProp result) then
        return (nodes, edges, diagnostics)
      let mut inputs : Array Expr := #[]
      let mut requirements : Array String := #[]
      for p in params do
        let binder ← p.fvarId!.getDecl
        if binder.binderInfo == .default then inputs := inputs.push p
        else if binder.binderInfo == .instImplicit then requirements := requirements.push (← pretty binder.type)
      if inputs.size != 1 then return (nodes, edges, diagnostics)
      let domain ← inferType inputs[0]!
      let some source := domain.getAppFn.constName? | return (nodes, edges, diagnostics)
      if isClass env source then return (nodes, edges, diagnostics)
      nodes := #[source, target]
      let gaps ← sorryPaths n
      let eqs ← equations n
      edges := edges.push (obj [("id", str n.toString), ("kind", str "function"),
        ("name", str n.toString), ("latex", toJson (latexLabel? env n)), ("source", str source.toString),
        ("target", str target.toString),
        ("sourceArguments", toJson (domain.getAppArgs.map (fun e => e.constName?.map Name.toString))),
        ("targetArguments", toJson (result.getAppArgs.map (fun e => e.constName?.map Name.toString))),
        ("scaffoldCompatible", toJson (params.size == 1 && ci.levelParams.isEmpty)),
        ("evidence", ← describe n),
        ("requirements", toJson requirements),
        ("status", str (if gaps.isEmpty then "checked" else "sorry")),
        ("sorryPaths", toJson (gaps.map (·.map Name.toString))),
        ("methods", toJson #[obj [("declaration", ← describe n), ("equations", toJson eqs)]])])
      return (nodes, edges, diagnostics)
    for node in newNodes do
      unless nodes.contains node do nodes := nodes.push node
    unless newEdges.isEmpty do edgeNames := edgeNames.push n
    edges := edges ++ newEdges
    diagnostics := diagnostics ++ notes
  for (n, type) in limits do
    try
      let (objects, arrows) ← limitParticipants type.getAppArgs nodes edgeNames
      for object in objects do
        unless nodes.contains object do nodes := nodes.push object
      let ci ← getConstInfo n
      let gaps ← sorryPaths n
      let kind := if type.getAppFn.constName? == some ``IsLimit then "limit" else "colimit"
      relationships := relationships.push (obj [("id", str n.toString), ("kind", str kind),
        ("nodes", toJson (objects.map Name.toString)), ("edges", toJson (arrows.map Name.toString)),
        ("status", str (if gaps.isEmpty && !(ci matches .axiomInfo _) then "proved" else "unproven")),
        ("evidence", ← describe n), ("sorryPaths", toJson (gaps.map (·.map Name.toString)))])
    catch error =>
      diagnostics := diagnostics.push s!"Relationship {n}: {← error.toMessageData.toString}"
  -- Keep payload types separate so they do not clutter the root graph.
  let mut pending := nodes
  let mut nodeJson : Array Json := #[]
  let mut internalTypes : Array Json := #[]
  let mut cursor := 0
  while cursor < pending.size && cursor < nodes.size + 256 do
    let name := pending[cursor]!
    let (description, dependencies) ← typeNode name
    if nodes.contains name then nodeJson := nodeJson.push description
    else internalTypes := internalTypes.push description
    for dependency in dependencies do
      unless pending.contains dependency do pending := pending.push dependency
    cursor := cursor + 1
  if cursor < pending.size then
    diagnostics := diagnostics.push "Internal type traversal stopped at 256 additional types; some payload internals are unavailable."
  return obj [("schemaVersion", toJson (1 : Nat)), ("scope", str scope.toString),
    ("relationships", toJson relationships), ("laws", toJson laws), ("nodes", toJson nodeJson), ("internalTypes", toJson internalTypes), ("edges", toJson edges), ("diagnostics", toJson diagnostics)]

/-- A bounded walk of the proof term, without unfolding referenced theorems. -/
private structure ConstructionState where
  nodes : Array Json := #[]
  edges : Array Json := #[]
  types : Array (Expr × String) := #[]
  visited : ExprSet := {}
  emitted : ExprSet := {}
  sorryCache : NameMap Bool := {}
  subtypes : Array (Expr × String) := #[]
  memberships : Array (Expr × Json) := #[]
  mapValues : Array (Expr × String) := #[]
  visits : Nat := 0
  dependentSkipped : Nat := 0
  truncated : Bool := false
  errors : Array String := #[]

private def constructionContext (e type : Expr) : MetaM (Array Json × Array Expr) := do
  let mut ids := (collectFVars (collectFVars {} e) type).fvarIds
  let mut descriptions := #[]
  let mut expressions := #[e, type]
  let mut cursor := 0
  while cursor < ids.size do
    if cursor >= 256 then throwError "Local context exceeded 256 dependencies"
    let localDecl ← ids[cursor]!.getDecl
    descriptions := descriptions.push (obj [("name", str localDecl.userName.toString),
      ("signature", str (← pretty localDecl.type)), ("proof", toJson (← isProp localDecl.type)),
      ("value", toJson (← (localDecl.value? true).mapM pretty))])
    expressions := expressions.push localDecl.type
    if let some value := localDecl.value? true then expressions := expressions.push value
    for dep in (collectFVars (collectFVars {} localDecl.type) ((localDecl.value? true).getD (mkSort .zero))).fvarIds do
      unless ids.contains dep do ids := ids.push dep
    cursor := cursor + 1
  return (descriptions, expressions)

private def constructionType (owner : Name) (state : IO.Ref ConstructionState) (type : Expr) : MetaM String := do
  if let some (_, id) := (← state.get).types.find? (fun (e, _) => e == type) then return id
  let id := s!"{owner}::constructionType:{(← state.get).types.size}"
  let label ← pretty type
  let (context, _) ← constructionContext type (← inferType type)
  let description := obj [("name", str label), ("signature", str label), ("typeExpression", toJson true),
    ("context", str owner.toString), ("localContext", toJson context),
    ("location", ← location owner), ("source", .null)]
  let related := (← state.get).types.filterMap fun (e, id) => if e.isFVar && type.containsFVar e.fvarId! then some id else none
  let node := obj [("id", str id), ("label", str label), ("kind", str "expressionType"), ("contextTypes", toJson related),
    ("closedType", toJson false), ("cases", toJson (#[] : Array Json)), ("declaration", description)]
  state.modify fun s => { s with nodes := s.nodes.push node, types := s.types.push (type, id) }
  return id

private def constructionHasSorry (state : IO.Ref ConstructionState) (expressions : Array Expr) : MetaM Bool := do
  let mut incomplete := false
  for expression in expressions do
    for constant in refs expression do
      let cached := (← state.get).sorryCache.find? constant
      let hasSorry ← match cached with
        | some value => pure value
        | none => do
          let value := (← collectAxioms constant).contains ``sorryAx
          state.modify fun s => { s with sorryCache := s.sorryCache.insert constant value }
          pure value
      if hasSorry then incomplete := true
  return incomplete

/-- Register the canonical inclusion of a subtype, without claiming it is inhabited. -/
private def registerSubtype (owner : Name) (state : IO.Ref ConstructionState) (subtype : Expr)
    (origin : String) : MetaM (Option String) := do
  let args := subtype.getAppArgs
  unless subtype.getAppFn.constName? == some ``Subtype && args.size == 2 do return none
  let subtype ← mkAppM ``Subtype #[args[1]!.eta]
  let args := subtype.getAppArgs
  if let some (_, id) := (← state.get).subtypes.find? (fun (e, _) => e == subtype) then
    if origin == "explicit" then
      state.modify fun s => { s with nodes := s.nodes.map fun node =>
        if (node.getObjValAs? String "id").toOption == some id then node.setObjVal! "subtypeOrigin" (str origin) else node }
    return some id
  if (← state.get).subtypes.size >= 32 || (← state.get).edges.size >= 64 then
    state.modify fun s => { s with truncated := true }
    return none
  let carrier := args[0]!
  if ← isProp carrier then return none
  let id ← constructionType owner state subtype
  let base ← constructionType owner state carrier
  let predicate ← pretty args[1]!
  state.modify fun s => { s with subtypes := s.subtypes.push (subtype, id), nodes := s.nodes.map fun node =>
    if (node.getObjValAs? String "id").toOption == some id then
      ((node.setObjVal! "subtypeOrigin" (str origin)).setObjVal! "carrier" (str base)).setObjVal! "predicate" (str predicate)
    else node }
  -- The displayed projection is the canonical derived map, not a source declaration.
  let expression ← withLocalDeclD `u subtype fun u => do
    let val ← mkAppM ``Subtype.val #[u]
    mkLambdaFVars #[u] val
  let (context, dependencies) ← constructionContext expression (← inferType expression)
  let incomplete ← constructionHasSorry state dependencies
  let evidence := obj [("name", str "Subtype.val"), ("signature", str (← pretty (← inferType expression))),
    ("expression", str (← pretty expression)), ("context", str owner.toString),
    ("localContext", toJson context), ("derived", str "Canonical subtype inclusion; does not certify membership or inhabitance."),
    ("source", .null), ("location", ← location owner)]
  let edge := obj [("id", str (id ++ "::inclusion")), ("name", str "Subtype.val"), ("label", str "inclusion"),
    ("kind", str "function"), ("origin", str "subtypeInclusion"), ("source", str id), ("target", str base),
    ("evidence", evidence), ("status", str (if incomplete then "sorry" else "checked")), ("methods", toJson (#[] : Array Json)),
    ("sorryPaths", toJson (#[] : Array Json))]
  state.modify fun s => { s with edges := s.edges.push edge }
  return some id

/-- A local proof of P value witnesses membership, not a universal factorization. -/
private def registerMembership (owner : Name) (state : IO.Ref ConstructionState) (proof : Expr)
    (proposition : Expr) (knownPredicate? : Option (Expr × Expr) := none) : MetaM Unit := do
  unless proposition.isApp || knownPredicate?.isSome do return
  -- Logical connectives/equalities are not expanded into arbitrary predicate slices
  -- by this initial pass. Explicit Subtype types with such predicates still work.
  if knownPredicate?.isNone && [``Eq, ``HEq, ``Ne, ``And, ``Or, ``Exists, ``Not].contains (proposition.getAppFn.constName?.getD .anonymous) then return
  let (predicate, value) := match knownPredicate? with
    | some pair => pair
    | none => (proposition.appFn!, proposition.appArg!)
  let predType ← whnf (← inferType predicate)
  unless predType.isForall && predType.bindingInfo! == .default do return
  let subtype? ← forallTelescopeReducing predType fun params result => do
    unless params.size == 1 && result == mkSort .zero do return none
    let carrier ← inferType params[0]!
    if carrier.isSort || (← isProp carrier) then return none
    return some (← mkAppM ``Subtype #[predicate])
  let some subtype := subtype? | return
  let some id ← registerSubtype owner state subtype "predicate" | return
  if (← state.get).memberships.size >= 64 then
    state.modify fun s => { s with truncated := true }
    return
  let (context, dependencies) ← constructionContext proof proposition
  let incomplete ← constructionHasSorry state dependencies
  let assumed ← if proof.isFVar then
      pure ((← proof.fvarId!.getDecl).value? true).isNone
    else if let some n := proof.getAppFn.constName? then
      pure ((← getConstInfo n) matches .axiomInfo _)
    else pure false
  let evidence := obj [("name", str (← pretty proposition)), ("signature", str (← pretty proposition)),
    ("expression", str (← pretty proof)), ("context", str owner.toString), ("localContext", toJson context),
    ("location", ← location owner), ("source", .null)]
  let record := obj [("subtype", str id), ("value", str (← pretty value)),
    ("status", str (if incomplete then "sorry" else if assumed then "assumed" else "checked")), ("evidence", evidence)]
  let value ← if value.isFVar then pure ((← value.fvarId!.getDecl).value? true |>.getD value) else pure value
  unless (← state.get).memberships.any (fun (v, r) => v == value && r == record) do
    state.modify fun s => { s with memberships := s.memberships.push (value, record) }

private def addConstruction (owner : Name) (state : IO.Ref ConstructionState) (e : Expr) (label? : Option Name) : MetaM Unit := do
  if (← state.get).emitted.contains e then return
  if (← state.get).edges.size >= 64 then
    state.modify fun s => { s with truncated := true }
    return
  let type ← inferType e
  if ← isProp type then return
  forallTelescopeReducing type fun inputs output => do
    if inputs.size != 1 then return
    let domain ← inferType inputs[0]!
    if output.containsFVar inputs[0]!.fvarId! then
      state.modify fun s => { s with dependentSkipped := s.dependentSkipped + 1 }
      return
    if domain.isSort || output.isSort then return
    if (← isProp domain) || (← isProp output) then return
    let source ← match ← registerSubtype owner state domain "explicit" with
      | some id => pure id
      | none => constructionType owner state domain
    let target ← match ← registerSubtype owner state output "explicit" with
      | some id => pure id
      | none => constructionType owner state output
    let (context, expressions) ← constructionContext e type
    let incomplete ← constructionHasSorry state expressions
    let code ← pretty e
    let label := label?.map Name.toString |>.getD code
    let id := s!"{owner}::construction:{(← state.get).edges.size}"
    let evidence := obj [("name", str label), ("signature", str (← pretty type)),
      ("expression", str code), ("context", str owner.toString), ("localContext", toJson context),
      ("location", ← location owner), ("source", .null)]
    let edge := obj [("id", str id), ("name", str label), ("label", str label),
      ("kind", str "function"), ("origin", str "proofExpression"),
      ("source", str source), ("target", str target), ("evidence", evidence),
      ("status", str (if incomplete then "sorry" else "checked")),
      ("sorryPaths", toJson (#[] : Array Json)), ("methods", toJson (#[] : Array Json))]
    state.modify fun s => { s with emitted := s.emitted.insert e, edges := s.edges.push edge, mapValues := s.mapValues.push (e, id) }

private partial def walkConstructions (owner : Name) (state : IO.Ref ConstructionState) (e : Expr) : MetaM Unit := do
  let s ← state.get
  if s.visited.contains e then return
  if s.visits >= 15000 then
    state.modify fun s => { s with truncated := true }
    return
  state.modify fun s => { s with visits := s.visits + 1, visited := s.visited.insert e }
  if e.getAppFn.constName? == some ``Subtype then discard <| registerSubtype owner state e "explicit"
  if e.getAppFn.constName? == some ``Subtype.mk && e.getAppArgs.size == 4 then
    let args := e.getAppArgs
    discard <| registerSubtype owner state (← inferType e) "explicit"
    registerMembership owner state args[3]! (← inferType args[3]!) (some (args[1]!, args[2]!))
  match e with
  | .lam name domain body info =>
    addConstruction owner state e none
    walkConstructions owner state domain
    withLocalDecl name info domain fun x => walkConstructions owner state (body.instantiate1 x)
  | .letE name type value body nondep =>
    if ← isProp type then registerMembership owner state value type
    discard <| registerSubtype owner state type "explicit"
    addConstruction owner state value (some name)
    walkConstructions owner state type
    walkConstructions owner state value
    withLetDecl name type value (fun x => walkConstructions owner state (body.instantiate1 x)) (nondep := nondep)
  | .app f x =>
    -- Elaborated `have` bindings may be lambda applications. Preserve their
    -- supplied values, especially sorry proofs used by a constructed function.
    match f.consumeMData with
    | .lam name domain body _ =>
      if ← isProp domain then registerMembership owner state x domain
      walkConstructions owner state x
      withLetDecl name domain x fun bound => walkConstructions owner state (body.instantiate1 bound)
    | _ =>
      let reduced := e.headBeta
      if reduced != e then walkConstructions owner state reduced
      else
        walkConstructions owner state f
        walkConstructions owner state x
  | .forallE name domain body info =>
    walkConstructions owner state domain
    withLocalDecl name info domain fun x => walkConstructions owner state (body.instantiate1 x)
  | .mdata _ body => walkConstructions owner state body
  | .proj _ _ body => walkConstructions owner state body
  | _ => pure ()

/-- Display the type parameters and function parameters of an existing theorem.
No wrapper declarations, new maps, or categorical witnesses are introduced. -/
def exportTheoremContext (name : Name) : MetaM Json := do
  let ci ← getConstInfo name
  unless ci matches .thmInfo _ do throwError "Expected a theorem, got {name}"
  let gaps ← sorryPaths name
  let mut supporting : Array Json := #[]
  for dep in (ci.value? true).map refs |>.getD #[] do
    if dep == name || dep.isInternal then continue
    if let some (.thmInfo _) := (← getEnv).find? dep then
      supporting := supporting.push (← describe dep)
  let declaration ← describe name
  let (nodes, edges, constructions) ← forallTelescopeReducing ci.type fun params _ => do
    let mut nodes : Array Json := #[]
    let mut typeIds : Array (FVarId × String) := #[]
    for p in params do
      let binder ← p.fvarId!.getDecl
      if binder.type.isSort && binder.type != mkSort .zero then
        let id := s!"{name}::type:{binder.userName}"
        typeIds := typeIds.push (p.fvarId!, id)
        let description := obj [("name", str binder.userName.toString),
          ("signature", str s!"{binder.userName} : {← pretty binder.type}"),
          ("context", str name.toString), ("location", ← location name), ("source", .null)]
        nodes := nodes.push (obj [("id", str id), ("label", str binder.userName.toString),
          ("kind", str "parameter"), ("closedType", toJson false),
          ("cases", toJson (#[] : Array Json)), ("declaration", description)])
    let mut edges : Array Json := #[]
    for p in params do
      let binder ← p.fvarId!.getDecl
      if ← isProp binder.type then continue
      let edge? ← forallTelescopeReducing binder.type fun inputs output => do
        if inputs.size != 1 then return none
        let domain ← inferType inputs[0]!
        let some source := typeIds.find? (fun (id, _) => domain == mkFVar id) | return none
        let some target := typeIds.find? (fun (id, _) => output == mkFVar id) | return none
        let description := obj [("name", str binder.userName.toString),
          ("signature", str s!"{binder.userName} : {← pretty binder.type}"),
          ("context", str name.toString), ("location", ← location name), ("source", .null)]
        return some (obj [("id", str s!"{name}::map:{binder.userName}"),
          ("name", str binder.userName.toString), ("kind", str "function"),
          ("source", str source.2), ("target", str target.2), ("evidence", description),
          ("status", str "checked"), ("sorryPaths", toJson (#[] : Array Json)),
          ("methods", toJson (#[] : Array Json)), ("parameter", toJson true)])
      if let some edge := edge? then edges := edges.push edge
    let state ← IO.mkRef ({ nodes, types := typeIds.map (fun (id, name) => (mkFVar id, name)) } : ConstructionState)
    for p in params do
      let binder ← p.fvarId!.getDecl
      let id := s!"{name}::map:{binder.userName}"
      if edges.any (fun edge => (edge.getObjValAs? String "id").toOption == some id) then
        state.modify fun s => { s with mapValues := s.mapValues.push (p, id) }
      let type ← inferType p
      discard <| registerSubtype name state type "explicit"
      if ← isProp type then registerMembership name state p type
    if let some value := ci.value? true then
      try walkConstructions name state (mkAppN value params).headBeta
      catch ex =>
        let message ← ex.toMessageData.toString
        state.modify fun s => { s with errors := s.errors.push s!"Construction extraction stopped: {message}" }
    else
      state.modify fun s => { s with errors := s.errors.push "The proof body is unavailable; no constructions could be extracted." }
    let result ← state.get
    let diagnostics := #["Extracted local function values and lambda expressions from the elaborated proof. Labels are pretty-printed expressions, not verbatim source. These maps may require the local variables and assumptions shown in the inspector."] ++
      (if result.truncated then #["Construction extraction stopped at 15000 expressions, 64 maps/memberships, or 32 subtypes; this view is incomplete."] else #[]) ++
      (if result.dependentSkipped > 0 then #[s!"Skipped {result.dependentSkipped} dependent function expressions; their codomains vary with the input."] else #[])
    let diagnostics := diagnostics ++ result.errors
    let memberships : Array Json := result.memberships.map fun pair =>
      let found : Option (Expr × String) := result.mapValues.find? (fun item => item.1 == pair.1)
      pair.2.setObjVal! "construction" (toJson (found.map (fun item => item.2)))
    let constructions := obj [("memberships", toJson memberships), ("nodes", toJson result.nodes), ("edges", toJson (edges ++ result.edges)),
      ("extractedCount", toJson result.edges.size), ("diagnostics", toJson diagnostics)]
    return (nodes, edges, constructions)
  return obj [("schemaVersion", toJson (1 : Nat)), ("scope", str name.toString),
    ("graphMode", str "theoremContext"), ("proofConstructions", constructions), ("nodes", toJson nodes), ("edges", toJson edges),
    ("internalTypes", toJson (#[] : Array Json)), ("relationships", toJson (#[] : Array Json)),
    ("diagnostics", toJson #["Original theorem context: objects are type parameters and arrows are function parameters, not new declarations. Other hypotheses and the conclusion are in the original theorem signature. No additional categorical structure is inferred."]),
    ("laws", toJson #[obj [("declaration", declaration), ("supporting", toJson supporting),
      ("status", str (if gaps.isEmpty then "checked" else "sorry")),
      ("sorryPaths", toJson (gaps.map (·.map Name.toString)))]])]

syntax (name := cateyeTheoremCmd) "#cateye_theorem " ident " to " str : command

@[command_elab cateyeTheoremCmd] def elabCateyeTheorem : CommandElab := fun stx => do
  let json ← liftTermElabM do exportTheoremContext stx[1].getId
  let path := stx[3].isStrLit?.getD "graph.json"
  IO.FS.writeFile path (json.pretty ++ "\n")
  logInfo m!"Cateye wrote {path}"

syntax (name := cateyeCmd) "#cateye " ident " to " str : command

@[command_elab cateyeCmd] def elabCateye : CommandElab := fun stx => do
  let scope := stx[1].getId
  let path := stx[3].isStrLit?.getD "graph.json"
  let json ← liftTermElabM do exportGraph scope
  IO.FS.writeFile path (json.pretty ++ "\n")
  logInfo m!"Cateye wrote {path}"

syntax (name := cateyeModulesCmd) "#cateye_modules" "[" ident,* "]" "to" str : command

@[command_elab cateyeModulesCmd] def elabCateyeModules : CommandElab := fun stx => do
  let names := stx[2].getSepArgs.map Syntax.getId
  if names.isEmpty then throwError "No project modules selected"
  let path := stx[5].isStrLit?.getD "graph.json"
  let json ← liftTermElabM do exportGraph .anonymous names
  IO.FS.writeFile path ((json.setObjVal! "scope" (str "Current project")).pretty ++ "\n")
  logInfo m!"Cateye wrote {path}"

end Cateye
