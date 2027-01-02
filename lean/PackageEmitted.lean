import LinkedSource
import PackageArrow

/-!
Read the bytes that will be shipped as an ESM bundle. Keep declaration
names and offsets as emitted. Exported names form a separate table, so
renaming a declaration cannot change the contracts of its callers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Package

open Linked

structure SourceUnit where
  body : UnitSource
  /-- Export name and the corresponding local declaration name. -/
  names : List (String × String)
  deriving Lean.ToExpr, Repr

namespace Emitted

abbrev Chars := List Char

-- Strings and regular expressions are outside the declaration grammar.
-- The reader has already consumed any module specifiers. Reject non-ASCII
-- input even in comments, including Unicode line and paragraph separators.
def mask : Bool → Chars → Chars
  | _, [] => []
  | false, '/' :: '/' :: rest => ' ' :: ' ' :: mask true rest
  | line, c :: rest =>
    if c == '\n' || c == '\r' then c :: mask false rest
    else (if line then ' ' else c) :: mask line rest

theorem mask_length (line : Bool) (cs : Chars) : (mask line cs).length = cs.length := by
  induction line, cs using mask.induct with
  | case1 => rfl
  | case2 _ ih => simp only [mask,List.length_cons,ih]
  | case3 line c rest h e ih =>
    rw [mask, ite_eq_left e, List.length_cons, ih, List.length_cons]
    exact h
  | case4 line c rest h e ih =>
    rw [mask, ite_eq_right e, List.length_cons, ih, List.length_cons]
    exact h

/-- A final export list follows the last complete declaration. Every
byte before it is consumed by the declaration parser, including all
internal functions. The list parser consumes the entire suffix. -/
def splitExports (acc : Chars) : Chars → Chars × Option Chars
  | [] => (acc.reverse, none)
  | 'e'::'x'::'p'::'o'::'r'::'t'::rest =>
    match Reader.skip rest with
    | '{'::tail => (acc.reverse, some tail)
    | _ => splitExports ('t'::'r'::'o'::'p'::'x'::'e'::acc) rest
  | c::rest => splitExports (c::acc) rest

private def exportEnd (tail : Chars) : Result (List (String × String)) := do
  let ';'::last := Reader.skip tail | reject "invalid-export" "expected a final semicolon"
  if !(Reader.skip last).isEmpty then reject "invalid-export" "trailing bundle code"
  return []

def exports : Nat → Chars → Result (List (String × String))
  | 0, _ => reject "parser-limit" "too many exported bindings"
  | n+1, cs => do
    let (id,tail) ← Reader.named cs
    let (name,tail) ← match Reader.token tail with
      | ("as",rest) => do
        let (name,tail) := Reader.token rest
        if !identifier name && name != "default" then
          reject "invalid-export" "expected an export name"
        pure (name,tail)
      | _ => pure (id,tail)
    let more ← match Reader.skip tail with
      | '}'::rest => exportEnd rest
      | ','::rest => exports n rest
      | _ => reject "invalid-export" "expected a comma or closing brace"
    return (name,id)::more

def declarations (offset : Nat) (cs : Chars) : Result (List Decl × List (String × String)) := do
  if cs.any (fun c => c.toNat ≥ 128) then reject "unsupported-source" "expected ASCII JavaScript"
  let (prefixBytes, last) := splitExports [] (mask false cs)
  let ds ← Arrow.parseAt offset prefixBytes
  let direct := ds.filterMap fun f => if f.exported then some (f.name,f.name) else none
  let extra ← match last with
    | some tail => exports 256 tail
    | none => pure []
  let names := direct ++ extra
  if (names.map Prod.fst).eraseDups.length != names.length then
    reject "duplicate-export" "ambiguous public binding"
  for (_,target) in extra do
    if !ds.any (·.name == target) then
      reject "missing-export" ("no local function named " ++ target)
  let marked := ds.map fun d => {d with exported := names.any (·.2 == d.name)}
  return (marked,names)

def finish (file : String) (links : List Import) (tail : Chars) (source contract : String) :
    Result SourceUnit := do
  let (ds,names) ← declarations (source.utf8ByteSize - tail.length) tail
  let locals := links.map Import.aliasName ++ ds.map Decl.name
  if locals.eraseDups.length != locals.length then reject "duplicate-binding" file
  let specs ← Contract.parseAll file contract
  let p ← Contract.link ds specs
  return ⟨⟨file,links,p,none⟩,names⟩

def artifact (file source contract : String) : Result SourceUnit := do
  if !Reader.fileName file then reject "invalid-module" file
  finish file [] (bytes source) source contract

end Emitted
end JsProof.Package
