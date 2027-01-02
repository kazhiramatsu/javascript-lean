import PackagePath

/-! Read package exports and re-derive every import from the exact source
    text. The supplied declaration reader receives the original file and
    contract, the resolved import prefix and the unconsumed source bytes. -/

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Package
open Linked (Import)
open Linked.Reader (Chars bindings fileChar skip token)

private def entry (p : String × Contract.Json) : Result (String × String) := do
  if !Path.exportKey p.1 then reject "invalid-export" p.1
  let .str spec := p.2 | reject "invalid-export" "expected a single string target"
  let some file := Path.target spec | reject "invalid-export" spec
  return (p.1,file)

/-- Retain manifest order. A subpath-only export table has no implicit root. -/
def manifest (raw : String) : Result (List (String × String)) := do
  let .obj fields ← Contract.parseJson raw | reject "invalid-package" "expected package.json object"
  let some (.str name) := fields.lookup "name" | reject "invalid-package" "missing name"
  if name.isEmpty then reject "invalid-package" "empty name"
  let some (.str "module") := fields.lookup "type" | reject "invalid-package" "expected type module"
  match fields.lookup "exports" with
  | some (.str spec) => return [← entry (".",.str spec)]
  | some (.obj pairs) =>
    if pairs.isEmpty then reject "invalid-export" "empty export table"
    pairs.mapM entry
  | _ => reject "invalid-export" "expected a string or explicit export table"

private def specifier (file : String) (offset : Nat) (xs : Chars) : Result (String × Chars) := do
  let quote :: rest := skip xs | reject "invalid-import" "missing module specifier" offset
  if quote != '"' && quote != '\'' then reject "invalid-import" "expected a quoted path" offset
  let inPath := fun c => fileChar c || c == '/'
  let path := String.ofList (rest.takeWhile inPath)
  let close :: tail := rest.dropWhile inPath | reject "invalid-import" "unterminated path" offset
  if close != quote then reject "invalid-import" "invalid path or closing quote" offset
  let some resolved := Path.resolve file path | reject "invalid-import" path offset
  let ';' :: tail := skip tail | reject "invalid-import" "expected a semicolon" offset
  return (resolved,tail)

def imports (file : String) (size : Nat) : Nat → Chars → Result (List Import × Chars)
  | 0,_ => reject "parser-limit" "too many imports"
  | n+1,xs => do
    let (word,tail) := token xs
    if word != "import" then return ([],xs)
    let pos := size - (skip xs).length
    let '{' :: tail := skip tail | reject "invalid-import" "expected named imports" pos
    let (names,tail) ← bindings 256 tail
    let ("from",tail) := token tail | reject "invalid-import" "expected from" pos
    let (fileName,tail) ← specifier file pos tail
    let (more,tail) ← imports file size n tail
    return (names.map (fun (id,a) => ⟨fileName,id,a,pos⟩) ++ more,tail)

/-- The tail starts immediately after the last import semicolon. Its
    offset in the original bytes is source.utf8ByteSize - tail.length. -/
def unitWith {α : Type}
    (finish : String → List Import → Chars → String → String → Result α)
    (file source contract : String) : Result α := do
  if !Path.fileName file then reject "invalid-module" file
  let (links,tail) ← imports file source.utf8ByteSize 256 (bytes source)
  finish file links tail source contract

private def triple : Contract.Json → Result (String × String × String)
  | .arr [.str file,.str source,.str contract] =>
    if Path.fileName file then .ok (file,source,contract) else reject "invalid-module" file
  | _ => reject "invalid-graph" "expected a file, source and contract triple"

/-- The module identity comes from the input triple and is checked for
    duplicates before invoking the declaration reader on any module. -/
def readWith {α : Type}
    (finish : String → List Import → Chars → String → String → Result α)
    (raw : String) : Result (List (String × String) × List α) := do
  let .arr [.str text,.arr items] ← Contract.parseJson raw |
    reject "invalid-package" "expected package.json text and an array of module triples"
  let exports ← manifest text
  if items.isEmpty then reject "empty-graph" "expected at least one module"
  let rows ← items.mapM triple
  let files := rows.map Prod.fst
  if files.eraseDups.length != files.length then
    reject "duplicate-module" "names must be unique within a package"
  let units ← rows.mapM fun (file,source,contract) =>
    atModule file (unitWith finish file source contract)
  return (exports,units)

theorem export_order :
    manifest r#"{"name":"demo","type":"module","exports":{"./z":"./lib/z.js","./a":"./a.mjs"}}"# =
      .ok [("./z","lib/z.js"),("./a","a.mjs")] ∧
    manifest r#"{"name":"demo","type":"module","exports":"./index.js"}"# =
      .ok [(".","index.js")] :=
  ⟨rfl,rfl⟩

theorem relative_import :
    unitWith (fun file links tail src spec => .ok (file,links,tail,src,spec))
      "src/app.js" "  import { a as x, b } from '../lib.js';\nexport {x};" "spec" =
      .ok ("src/app.js",[⟨"lib.js","a","x",2⟩,⟨"lib.js","b","b",2⟩],
        bytes "\nexport {x};","  import { a as x, b } from '../lib.js';\nexport {x};","spec") := rfl

theorem duplicate_first {α : Type}
    (finish : String → List Import → Chars → String → String → Result α) :
    readWith finish
      r#"["{\"name\":\"demo\",\"type\":\"module\",\"exports\":\"./a.js\"}",[["a.js","a","1"],["a.js","b","2"]]]"# =
      reject "duplicate-module" "names must be unique within a package" := rfl

end JsProof.Package
