module

public import L4YAML.Parser.Composition
public import Std.Data.HashMap

public section

namespace Pudding.Templates

abbrev Settings := Std.HashMap String L4YAML.YamlValue

def readSettings (root : System.FilePath) : IO Settings := do
  let path := root / "site.yml"
  unless ← path.pathExists do return {}
  let document ← IO.ofExcept <| (L4YAML.TokenParser.parseYamlSingle (← IO.FS.readFile path)).mapError
    fun err => s!"{path}: {repr err}"
  let .mapping _ pairs .. := document | throw (IO.userError "site.yml must contain a mapping")
  let mut settings := {}
  for (key, value) in pairs do
    if let .scalar k := key then settings := settings.insert k.content value
  return settings

def expand (source text : String) (settings : Settings) : Except String String := do
  let first :: parts := text.splitOn "{{" | return text
  let mut result := first
  for part in parts do
    let token := part.takeWhile (fun c => c != '}')
    let rest := part.dropWhile (fun c => c != '}')
    let expr := token.trimAscii.toString
    let key := (expr.drop 5).toString
    if rest.startsWith "}}" && expr.startsWith "site." && !key.isEmpty &&
        key.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') then
      let some value := settings[key]? | throw s!"{source} needs site.{key} in site.yml"
      let .scalar scalar := value | throw s!"{source} needs a scalar for site.{key}"
      result := result ++ scalar.content ++ (rest.drop 2).toString
    else
      result := result ++ "{{" ++ part
  return result

end Pudding.Templates
