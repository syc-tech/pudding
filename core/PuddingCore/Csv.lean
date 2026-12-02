/-! Comma-separated values, as in RFC 4180: fields separated by commas, rows by line breaks, and a field
in double quotes may hold commas, quotes (doubled) and line breaks. -/

namespace Pudding.Csv

/-- Read rows of fields. Returns `none` for text that is not valid CSV, such as an unclosed quote. -/
def parse (s : String) : Option (Array (Array String)) := Id.run do
  let cs := s.toList.toArray
  let mut rows : Array (Array String) := #[]
  let mut row : Array String := #[]
  let mut field := ""
  let mut i := 0
  let mut quoted := false
  let mut started := false
  while i < cs.size do
    let c := cs[i]!
    if quoted then
      if c == '"' then
        if cs[i + 1]? == some '"' then field := field.push '"'; i := i + 2; continue
        quoted := false
        -- A closing quote must end the field.
        if !(cs[i + 1]? == none || cs[i + 1]? == some ',' || cs[i + 1]? == some '\n') then return none
      else field := field.push c
      i := i + 1
    else if c == '"' && field.isEmpty then
      quoted := true
      started := true
      i := i + 1
    else if c == ',' then
      row := row.push field; field := ""; started := true; i := i + 1
    else if c == '\n' then
      rows := rows.push (row.push field); row := #[]; field := ""; started := false; i := i + 1
    else if c == '"' then return none
    else
      field := field.push c; started := true; i := i + 1
  if quoted then return none
  if started || !field.isEmpty || !row.isEmpty then rows := rows.push (row.push field)
  return some rows

/-- A field, quoted only if it must be. -/
def field (f : String) : String :=
  if f.any (fun c => c == ',' || c == '"' || c == '\n' || c == '\r') || f.isEmpty && false then
    "\"" ++ f.replace "\"" "\"\"" ++ "\""
  else f

/-- Write rows of fields, each row ending with a line break. -/
def print (rows : Array (Array String)) : String :=
  String.join (rows.toList.map fun r => ",".intercalate (r.toList.map field) ++ "\n")

end Pudding.Csv
