import PuddingCore.Content
import PuddingCore.Csv

/-! Datasets and charts as Markdown fences. A dataset is ```` ```dataset name=NAME ```` with CSV, its first
row naming the columns. A chart is ```` ```chart ```` with `key: value` lines: `type` (`bar`, `line` or
`scatter`), `data` (a dataset's name), `x`, `y` and an optional `title`. -/

namespace Pudding.Data

def validName (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.isAlphanum || c == '-' || c == '_'

def datasetName (info : String) : Option String :=
  match info.splitOn " " with
  | ["dataset", setting] =>
    match setting.splitOn "=" with
    | ["name", n] => if validName n then some n else none
    | _ => none
  | _ => none

def dataset? (info body : String) : Option Block := do
  let name ← datasetName info
  let rows ← Csv.parse body
  let columns ← rows[0]?
  let rest := rows.extract 1 rows.size
  if columns.isEmpty || rest.any (·.size != columns.size) then none
  return .dataset name columns rest

def datasetBody (columns : Array String) (rows : Array (Array String)) : String := Csv.print (#[columns] ++ rows)

def chartKinds : List String := ["bar", "line", "scatter"]

def chart? (body : String) : Option Block := do
  let lines := (body.splitOn "\n").filter (!·.trimAscii.isEmpty)
  let mut fields : List (String × String) := []
  for line in lines do
    let [k, v] := (line.splitOn ": ").take 2 |> fun xs => if xs.length == 2 then xs else [] | none
    let v := (line.drop (k.length + 2)).toString
    unless ["type", "data", "x", "y", "title"].contains k do none
    fields := fields ++ [(k, v)]
  let kind := (fields.lookup "type").getD "bar"
  unless chartKinds.contains kind do none
  return .chart kind (← fields.lookup "data") (← fields.lookup "x") (← fields.lookup "y") ((fields.lookup "title").getD "")

def chartBody (kind dataset x y title : String) : String :=
  s!"type: {kind}\ndata: {dataset}\nx: {x}\ny: {y}\n" ++ (if title.isEmpty then "" else s!"title: {title}\n")

/-- An include is one `https://` URL on a line of its own. -/
def include? (body : String) : Option Block :=
  match (body.splitOn "\n").filter (!·.trimAscii.isEmpty) with
  | [line] =>
    let url := line.trimAscii.toString
    if url.startsWith "https://" && !url.any (fun c => c == ' ' || c.toNat < 32) then some (.include url) else none
  | _ => none

def includeBody (url : String) : String := url ++ "\n"

/-- A fence's block, if it is a dataset, a chart or an include. -/
def fenced (info body : String) : Option Block :=
  if info.startsWith "dataset" then dataset? info body
  else if info == "chart" then chart? body
  else if info == "include" then include? body
  else none

end Pudding.Data
