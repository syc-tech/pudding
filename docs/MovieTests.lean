import MovieExample
import Std.Http.Test.Helpers

open Lean Pudding Pudding.Plugins

private def readOnly : Module [] where
  query _ _ := pure Lean.Json.null

#check_failure MovieExample.registry.register "movies" [] readOnly
#check_failure Registry.empty.register "Bad name" [] readOnly
#check_failure Registry.empty.register "" [] readOnly
#check_failure (⟨" \t\n", by decide⟩ : MovieExample.Title)
#check_failure Registry.empty.register "untrusted" [] MovieExample.plugin
#check_failure fun (ctx : Context []) => ctx.query String
#check_failure fun (ctx : Context [.readOwn]) => ctx.publicPages
#check_failure ({ run := fun _ _ => pure (Lean.Json.null, #[]) } : WriteAction [.readOwn])

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def edit (movie origin value : String) (rev := 0) : Lean.Json :=
  Lean.Json.mkObj [("movie", toJson movie), ("revision", toJson rev), ("title",
    Lean.Json.mkObj [("origin", toJson origin), ("value", toJson value)])]

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let registry := MovieExample.registry.register "second" [.readOwn, .writeOwn] MovieExample.plugin
  let some first := registry.find? "movies" | throw (IO.userError "movies missing")
  let some second := registry.find? "second" | throw (IO.userError "second missing")
  let baseline ← IO.ofExcept (first.query Lean.Json.null)
  check ((← IO.ofExcept (baseline.getObjValAs? String "currentTitle")) == "Arrival") "Lean-only catalog"
  check (!(first.apply (edit "stalker" "create" "Outside")).isOk) "collection predicate"
  check (!(first.apply (edit "alien" "create" "Wrong source")).isOk) "existing only"
  check (!(first.apply (edit "solaris" "existing" "Arrival")).isOk) "create only"
  check (!(first.apply (edit "arrival" "existing" "Unknown")).isOk) "unlisted candidate"
  check (!(first.apply (edit "arrival" "create" "  ")).isOk) "nonblank proof at the boundary"
  let (_, db) ← IO.ofExcept (first.apply (edit "arrival" "existing" "Alien"))
  let (_, db) ← IO.ofExcept (first.apply (edit "solaris" "create" "Ocean") db)
  let path := dir / "saved.pudding"
  db.save path
  let saved ← PuddingDB.Store.load path
  let updated ← IO.ofExcept (first.query Lean.Json.null saved)
  check ((← IO.ofExcept (updated.getObjValAs? String "currentTitle")) == "Alien") "persistent retitle"
  check (!(first.apply (edit "arrival" "create" "Stale") saved).isOk) "stale form"
  check ((← IO.ofExcept (second.query Lean.Json.null saved)) == baseline) "namespace isolation"
  check ((← IO.ofExcept (saved.query MovieExample.Movie)).isEmpty) "plugin additions stay scoped"
  IO.FS.writeFile (dir / "index.md") "# Offline"
  let site ← Pudding.readResponse dir
  check (site.pages.size == 1 && !(← (Pudding.databasePath dir).pathExists)) "serve pages without snapshot"
  let handler := Web.handler dir (readResponse dir) (Web.pluginEndpoints dir registry)
  let get := "GET /api/plugins/movies?movie=solaris HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
  Std.Http.Internal.Test.checkTimed "module read" 3000 get handler.onRequest fun bytes => do
    let raw := String.fromUTF8! bytes
    check (raw.startsWith "HTTP/1.1 200" && raw.contains "Solaris") "database-free endpoint"
  let body := (edit "arrival" "create" "New Arrival").compress
  let post := "POST /api/plugins/movies HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n" ++
    s!"Content-Type: application/json\r\nContent-Length: {body.utf8ByteSize}\r\n"
  Std.Http.Internal.Test.checkTimed "reject cross-site form" 3000 (post ++ "\r\n" ++ body) handler.onRequest fun bytes =>
    check ((String.fromUTF8! bytes).startsWith "HTTP/1.1 403") "missing action header"
  check (!(← (databasePath dir).pathExists)) "reading should not create a snapshot"
  let submit := fun (extra : String) (expected : String) => do
    Std.Http.Internal.Test.checkTimed "authenticated module action" 3000
      (post ++ "X-Pudding-Action: movies\r\n" ++ extra ++ "\r\n" ++ body) handler.onRequest fun bytes =>
        check ((String.fromUTF8! bytes).startsWith ("HTTP/1.1 " ++ expected)) ("expected " ++ expected)
  submit "" "401"
  let testPassword := "test fixture long password"
  let registrationPost := fun (path mime origin body : String) =>
    s!"POST {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\nContent-Type: {mime}\r\n" ++
    s!"Content-Length: {body.utf8ByteSize}\r\n{origin}\r\n{body}"
  let apiRegister := fun (login password : String) =>
    registrationPost "/api/auth/register" "application/json" ""
      (Lean.Json.mkObj [("login", toJson login), ("password", toJson password), ("role", "admin")]).compress
  let expectRegistration := fun (request status fragment : String) =>
    Std.Http.Internal.Test.checkTimed "registration" 3000 request handler.onRequest fun bytes => do
      let raw := String.fromUTF8! bytes
      check (raw.startsWith ("HTTP/1.1 " ++ status) && raw.contains fragment) s!"registration {status}"
      check (!raw.contains testPassword && !raw.contains "argon2idV1") "registration exposed credentials"
  expectRegistration (apiRegister "invalid name" testPassword) "400" "login"
  expectRegistration (apiRegister "viewer" "short") "400" "password"
  expectRegistration (apiRegister "Viewer" testPassword) "201" "\"role\":\"reader\""
  expectRegistration (apiRegister "VIEWER" "another long password") "409" "unavailable"
  let browserRegistration := registrationPost "/account/register" "application/x-www-form-urlencoded"
  let fields := "login=newcomer&password=test+fixture+long+password"
  expectRegistration (browserRegistration "Origin: https://example.org\r\n" fields) "403" "origin"
  expectRegistration (browserRegistration "Origin: http://localhost\r\n" fields) "303" "/account?registered=1"
  discard <| Auth.addUser dir "editor" .editor testPassword
  let staging := dir / ".pudding" / "auth" / "accounts.json.writing"
  IO.FS.writeFile staging "interrupted write"
  let .success _ _ ← Auth.login dir "editor" testPassword | throw (IO.userError "login after interrupted write")
  check (!(← staging.pathExists)) "stale account staging file"
  let records ← IO.FS.readFile (dir / ".pudding" / "auth" / "accounts.json")
  check (!records.contains testPassword) "plaintext password persisted"
  let state ← IO.ofExcept (Lean.Json.parse records)
  let entries ← IO.ofExcept (state.getObjValAs? (Array Lean.Json) "accounts")
  -- A snapshot from before public registration carries no registration timestamps.
  let oldState := Lean.Json.mkObj [("accounts", Lean.Json.arr entries), ("sessions", Lean.Json.arr #[]),
    ("failures", Lean.Json.arr #[])]
  IO.FS.writeFile (dir / ".pudding" / "auth" / "accounts.json") oldState.compress
  check ((← Auth.users dir).size == 3) "older account files remain readable"
  for n in [:5] do expectRegistration (apiRegister s!"reader{n}" testPassword) "201" "reader"
  expectRegistration (apiRegister "too-many" testPassword) "429" "Retry-After"
  let a ← IO.ofExcept (entries[0]!.getObjVal? "argon2idV1")
  let b ← IO.ofExcept (entries[1]!.getObjVal? "argon2idV1")
  check (a != b) "fresh salts for the same password"
  let browserLogin := "login=editor&password=test+fixture+long+password"
  let loginHead := "POST /account/login HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n" ++
    s!"Content-Type: application/x-www-form-urlencoded\r\nContent-Length: {browserLogin.utf8ByteSize}\r\n"
  Std.Http.Internal.Test.checkTimed "browser login" 3000
    (loginHead ++ "Origin: http://localhost\r\n\r\n" ++ browserLogin) handler.onRequest fun bytes => do
      let raw := String.fromUTF8! bytes
      check (raw.startsWith "HTTP/1.1 303" && raw.contains "__Host-pudding=" &&
        raw.contains "HttpOnly; Secure; SameSite=Strict") "browser session cookie"
  Std.Http.Internal.Test.checkTimed "cross-origin login" 3000
    (loginHead ++ "Origin: https://example.org\r\n\r\n" ++ browserLogin) handler.onRequest fun bytes =>
      check ((String.fromUTF8! bytes).startsWith "HTTP/1.1 403") "login origin check"
  let tokenRequest := (Lean.Json.mkObj [("login", "viewer"), ("password", testPassword)]).compress
  Std.Http.Internal.Test.checkTimed "API login" 3000
    ("POST /api/auth/token HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\nContent-Type: application/json\r\n" ++
      s!"Content-Length: {tokenRequest.utf8ByteSize}\r\n\r\n" ++ tokenRequest) handler.onRequest fun bytes => do
      let raw := String.fromUTF8! bytes
      check (raw.startsWith "HTTP/1.1 200" && raw.contains "access_token" && !raw.contains "argon2idV1") "API access token"
  let .denied ← Auth.login dir "editor" "wrong" | throw (IO.userError "accepted invalid password")
  let .success _ viewerToken ← Auth.login dir "viewer" testPassword | throw (IO.userError "viewer login failed")
  submit ("Authorization: Bearer " ++ viewerToken ++ "\r\n") "403"
  let .success _ token ← Auth.login dir "editor" testPassword | throw (IO.userError "editor login failed")
  let .forbidden ← Auth.administer dir token .list | throw (IO.userError "editor accessed administration")
  discard <| Auth.addUser dir "owner" .admin testPassword
  let .success _ admin ← Auth.login dir "owner" testPassword | throw (IO.userError "admin sign-in failed")
  let .ok us ← Auth.administer dir admin (.add "another" .reader testPassword)
    | throw (IO.userError "admin could not create a user")
  check (us.any (·.login == "another")) "admin user directory"
  let some actor ← Auth.authenticate dir token | throw (IO.userError "valid token")
  let clock := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  let secret ← IO.FS.readBinFile (dir / ".pudding" / "auth" / "signing.key")
  let original := (token.splitOn ".")[1]!
  let some payload := Leancrypto.Codec.Base64Url.decodeString original | throw (IO.userError "token encoding")
  let claims ← IO.ofExcept (Lean.Json.parse (String.fromUTF8! payload))
  for (field, change) in #[("exp", toJson (clock - 1)), ("aud", toJson "other"),
      ("iss", toJson "other"), ("sub", toJson (actor.user.id ++ "x"))] do
    let .ok invalid := Jose.Pure.token .hs256 (.oct secret) "{\"alg\":\"HS256\",\"typ\":\"at+jwt\"}"
        ((claims.setObjVal! field change).compress) | throw (IO.userError "invalid fixture")
    check ((← Auth.authenticate dir invalid).isNone) s!"JWT {field} validation"
  submit ("Authorization: Bearer " ++ token ++ "x\r\n") "401"
  submit ("Authorization: Bearer " ++ token ++ "\r\n") "200"
  let some principal ← Auth.authenticate dir token | throw (IO.userError "valid JWT rejected")
  Auth.logout dir principal
  submit ("Authorization: Bearer " ++ token ++ "\r\n") "401"
  let .success _ old ← Auth.login dir "editor" testPassword | throw (IO.userError "second login failed")
  Auth.changeUser dir "editor" (.enabled false)
  submit ("Authorization: Bearer " ++ old ++ "\r\n") "401"
  let .denied ← Auth.login dir "editor" testPassword | throw (IO.userError "disabled account signed in")
  Auth.changeUser dir "editor" (.enabled true)
  Auth.changeUser dir "editor" (.password "a different test password")
  let .denied ← Auth.login dir "editor" testPassword | throw (IO.userError "old password accepted")
  let persisted := (← Pudding.checkout dir).stored
  let edited ← IO.ofExcept (first.query Lean.Json.null persisted)
  check ((← IO.ofExcept (edited.getObjValAs? String "currentTitle")) == "New Arrival") "HTTP action persisted"
  IO.println "Movie form, registration, isolation and optional-database checks passed."
