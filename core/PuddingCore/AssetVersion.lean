import PuddingCore.EditorAssets

namespace Pudding.EditorAssets

/-- A version of the editor's files, put in their addresses so browsers fetch them again whenever they
change, and may keep them otherwise. -/
def version : String := toString (files.foldl (fun h (_, body) => mixHash h (hash body)) 7)

end Pudding.EditorAssets
