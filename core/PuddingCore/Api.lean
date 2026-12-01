import PuddingDB
import PuddingCore.Response

namespace Pudding.API

def siteResponse (db : PuddingDB.Store) : Except String SiteResponse := do
  let pages ← db.query Page PuddingDB.publicScope
  return ⟨pages.map PageResponse.ofPage⟩

end Pudding.API
