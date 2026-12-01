import PuddingCore.Content

namespace Pudding.API

/-- Public page data that a UI can consume independently of the store. -/
structure PageResponse where
  route : String
  title : String
  blocks : Array Block
  deriving Lean.ToJson, Lean.FromJson, BEq

structure SiteResponse where
  pages : Array PageResponse
  deriving Lean.ToJson, Lean.FromJson, BEq

def PageResponse.ofPage (page : Page) : PageResponse :=
  ⟨page.path, page.title, page.blocks⟩

end Pudding.API
