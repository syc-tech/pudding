import PuddingDB.Value

/-! Deriving handlers for `Encode` and `Decode`. Types with proof fields need handwritten instances,
so that decoding checks the proof again. -/

namespace PuddingDB.Deriving
open Lean Elab Command Term Meta Parser.Term
open Lean.Elab.Deriving

/-- The bound variables and predicates of a constructor's arguments. -/
private def arguments (info : InductiveVal) (ctor : ConstructorVal) : TermElabM (Array (Ident × String)) :=
  forallTelescopeReducing ctor.type fun xs _ => do
    let mut result := #[]
    for j in [0:ctor.numFields] do
      let decl ← xs[info.numParams + j]!.fvarId!.getDecl
      if ← isProp decl.type then
        throwError "{ctor.name} has a proof field. Write its Encode and Decode instances by hand."
      result := result.push (mkIdent (← mkFreshUserName `a), argumentName decl.userName j)
    checkArgumentNames ctor.name (result.map Prod.snd)
    return result

private def encodeBody (header : Header) (info : InductiveVal) : TermElabM Term := do
  let discrs ← mkDiscrs header info
  let mut alts := #[]
  for name in info.ctors do
    let args ← arguments info (← getConstInfoCtor name)
    let params ← (Array.range info.numParams).mapM fun _ => `(_)
    let vars : Array Term := args.map fun (x, _) => x
    let pattern ← `(@$(mkIdent name):ident $(params ++ vars):term*)
    let pairs ← args.mapM fun (x, key) => `(($(quote key), PuddingDB.Encode.encode $x:ident))
    let rhs ← `(PuddingDB.Value.make $(quote name.toString) #[$pairs,*])
    alts := alts.push (← `(matchAltExpr| | $pattern:term => $rhs:term))
  `(match $[$discrs],* with $alts:matchAlt*)

private def decodeBody (value : Ident) (info : InductiveVal) : TermElabM Term := do
  let mut body ← `(Except.error "no data constructor matched")
  for name in info.ctors.reverse do
    let args ← arguments info (← getConstInfoCtor name)
    let vars := args.map Prod.fst
    let keys : Array Term := args.map fun (_, key) => quote key
    let values := mkIdent (← mkFreshUserName `values)
    let mut result ← `(Except.ok ($(mkIdent name):ident $vars*))
    for j in (List.range args.size).reverse do
      result ← `(Except.bind (PuddingDB.Decode.decode $values[$(quote j)]!) fun $(vars[j]!):ident => $result)
    body ← `(match PuddingDB.Value.fields? $value $(quote name.toString) #[$keys,*] with
      | some $values:ident => $result
      | none => $body)
  return body

private def auxiliary (cls : Name) (ctx : Deriving.Context) (i : Nat) : TermElabM Command := do
  let info := ctx.typeInfos[i]!
  unless info.numIndices == 0 do throwError "indexed type {info.name} is not supported"
  let encoding := cls == ``Encode
  let header ← mkHeader cls (if encoding then 1 else 0) info
  let value := mkIdent (← mkFreshUserName `value)
  let mut binders := header.binders
  unless encoding do binders := binders.push (← `(bracketedBinderF| ($value : PuddingDB.Value)))
  let mut body ← if encoding then encodeBody header info else decodeBody value info
  let result ← if encoding then `(PuddingDB.Value) else `(Except String $(header.targetType))
  let name := mkIdent ctx.auxFunNames[i]!
  if ctx.usePartial || info.isRec then
    body ← mkLet (← mkLocalInstanceLetDecls ctx cls header.argNames) body
    `(partial def $name:ident $binders:bracketedBinder* : $result := $body)
  else
    `(def $name:ident $binders:bracketedBinder* : $result := $body)

private def handler (cls : Name) (pre : String) (names : Array Name) : CommandElabM Bool := do
  unless !names.isEmpty && (← names.allM isInductive) do return false
  for name in names do
    let cmds ← liftTermElabM do
      let ctx ← mkContext cls pre name
      let defs ← (Array.range ctx.typeInfos.size).mapM (auxiliary cls ctx)
      let block ← `(mutual $defs:command* end)
      return #[block] ++ (← mkInstanceCmds ctx cls #[name])
    cmds.forM elabCommand
  return true

initialize
  registerDerivingHandler ``Encode (handler ``Encode "encode")
  registerDerivingHandler ``Decode (handler ``Decode "decode")

end PuddingDB.Deriving
