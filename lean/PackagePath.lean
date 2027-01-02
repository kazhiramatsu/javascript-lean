import LinkedSource

/-! Exact, package-root-relative module names. Slash is the only separator.
    Consume leading parent steps against the importer's directory without
    rewriting any other component, decoding URLs or guessing extensions. -/

set_option backward.match.sparseCases false

namespace JsProof.Package.Path
open Linked.Reader (Chars fileChar)

/-- Reverse path order, keeping empty components so they can be rejected.
    All successful paths consist of ASCII bytes. -/
private def split (part : Chars) (dirs : List String) : Chars → List String
  | [] => String.ofList part.reverse :: dirs
  | '/' :: rest => split [] (String.ofList part.reverse :: dirs) rest
  | c :: rest => split (c :: part) dirs rest

def component (s : String) : Bool :=
  let cs := bytes s
  let lower := String.ofList (cs.map Char.toLower)
  !cs.isEmpty && cs.all fileChar && s != "." && s != ".." &&
    lower != "node_modules" && lower != ".git"

def fileName (s : String) : Bool :=
  match split [] [] (bytes s) with
  | base :: dirs => Linked.Reader.fileName base && dirs.all component
  | [] => false

def exportKey (key : String) : Bool :=
  match bytes key with
  | ['.'] => true
  | '.' :: '/' :: rest => (split [] [] rest).all component
  | _ => false

private def checked (s : String) := if fileName s then some s else none

def target (raw : String) : Option String :=
  match bytes raw with
  | '.' :: '/' :: rest => checked (String.ofList rest)
  | _ => none

private def prepend (dirs : List String) (tail : Chars) : String :=
  dirs.foldl (fun path dir => dir ++ "/" ++ path) (String.ofList tail)

-- Each "../" consumes one existing directory. A "./" prefix never
-- enters this branch, so "./../" and ".././" remain invalid paths.
private def climb : List String → Chars → Option String
  | [], _ => none
  | _ :: dirs, '.' :: '.' :: '/' :: rest => climb dirs rest
  | _ :: dirs, rest => some (prepend dirs rest)

private def candidate (file spec : String) : Option String := do
  guard (fileName file)
  let _ :: dirs := split [] [] (bytes file) | none
  match bytes spec with
  | '.' :: '/' :: rest => some (prepend dirs rest)
  | '.' :: '.' :: '/' :: rest => climb dirs rest
  | _ => none

def resolve (file spec : String) : Option String :=
  (candidate file spec).bind checked

theorem resolved_file {file spec found} (ok : resolve file spec = some found) :
    fileName found = true := by
  rw [resolve] at ok
  cases eq : candidate file spec with
  | none => rw [eq] at ok; cases ok
  | some path =>
    rw [eq,Option.bind_some,checked] at ok
    cases hit : fileName path with
    | false => rw [hit] at ok; cases ok
    | true => rw [hit] at ok; cases ok; exact hit

theorem relative_paths :
    resolve "a/b/index.js" "./util/o$.mjs" = some "a/b/util/o$.mjs" ∧
    resolve "a/b/index.js" "../lib.js" = some "a/lib.js" ∧
    resolve "a/b/index.js" "../../lib.js" = some "lib.js" :=
  ⟨rfl,rfl,rfl⟩

theorem no_escape :
    resolve "index.js" "../lib.js" = none ∧
    resolve "a/index.js" "../../lib.js" = none ∧
    resolve "a/index.js" "./../lib.js" = none ∧
    resolve "a/index.js" ".././lib.js" = none ∧
    resolve "a/index.js" "./util/../lib.js" = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem exact_components :
    exportKey "." = true ∧ exportKey "./sub/path" = true ∧
    exportKey "./sub/*" = false ∧ target "./src/file.js" = some "src/file.js" ∧
    target "./src//file.js" = none ∧ target "./src/.GiT/file.js" = none ∧
    resolve "src/main.js" "../NODE_modules/lib.js" = none ∧
    resolve "src/main.js" "./x%2fy.js" = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Package.Path
