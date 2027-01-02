import PackageAlignment

/-! Human-facing details for a failed alignment. The original result of
    align is authoritative. Neither structural hints nor bounded executions
    below are used to decide whether two modules correspond. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Package
open Lean (Json toJson)

namespace Mismatch
open PackageRename (Table sameExpr sameFunction)

private def report (file : String) (d : Diagnostic) (fn : Option String := none) : Json :=
  Json.mkObj [("code",.str d.code), ("message",.str d.message), ("module",.str file),
    ("offset",toJson d.offset), ("function",toJson fn)]

private def value : Value → String
  | .boolean b => toString b
  | .big x => if x.natAbs < 10^80 then toString x ++ "n" else "a large BigInt"

private def operation : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .eq => "==="
  | .andOp => "&&"
  | .orOp => "||"

private def parts (names : Table) : Expr → String × List Expr
  | .lit v => ("literal " ++ value v, [])
  | .var x _ => ("variable " ++ x, [])
  | .neg a => ("unary minus", [a])
  | .bin op a b => ("operator " ++ operation op, [a,b])
  | .cond a b c => ("conditional", [a,b,c])
  | .bind x _ a b => ("local " ++ x, [a,b])
  | .call x _ args => ("call to " ++ (names.lookup x).getD x, args)

-- The comparison ignores offsets. Describe the first differing node in
-- the same structural order, translating calls through the proposed table.
private def difference (names : Table) : Nat → Expr → Expr → String
  | 0, _, _ => "different nested expressions"
  | n+1, a, b =>
    let (x,xs) := parts names a
    let (y,ys) := parts [] b
    if x != y then "expected " ++ x ++ ", found " ++ y
    else if xs.length != ys.length then
      x ++ " expected " ++ toString xs.length ++ " arguments, found " ++ toString ys.length
    else match (xs.zip ys).find? (fun (l,r) => !sameExpr names l r) with
      | some (l,r) => difference names n l r
      | none => "different expressions"

private def outcome : Completion → String
  | .ret x => "returns " ++ value x
  | .rangeError => "throws RangeError"

-- Direct inputs to this function only. They need not be reachable from
-- a public entry. Never turn an exhausted budget into a difference.
private def exampleOf (p q : Program) (f g : Function) : String := Id.run do
  if f.domain.length > 4 || f.domain != g.domain then return ""
  let samples := [0,1,-1,2,-2].map fun (x : Int) =>
    f.domain.map fun k => match k with
      | .bigint => Value.big x
      | .boolean => Value.boolean (x != 0)
  for args in samples ++ (Search.inputs [] f.domain).take 8 do
    if condition f args != some true then continue
    let .done a _ := run p 48 (start f args) | continue
    let .done b _ := run q 48 (start g args) | continue
    if a != b && outcome a != outcome b then
      let input := String.intercalate ", " (args.map value)
      return ". On direct input (" ++ input ++ "), source " ++ outcome a ++
        " and output " ++ outcome b
  return ""

private def body (d : Diagnostic) (file : String) (p q : Program) (names : Table) (runnable : Bool) :
    Option Json :=
  names.findSome? fun (x,y) => do
    let f ← lookup p x
    let g ← lookup q y
    let reason ←
      if f.params != g.params then
        some ("expected parameters (" ++ String.intercalate ", " f.params ++
          "), found (" ++ String.intercalate ", " g.params ++ ")")
      else if !sameFunction names f g then
        some (difference names 256 f.body g.body ++ (if runnable then exampleOf p q f g else ""))
      else if !Bridge.sameSpec f g then some "different contracts"
      else none
    let summary := "Comparing " ++ x ++ " with " ++ y ++ ", " ++ reason
    let message := if runnable then summary else d.message ++ ". " ++ summary
    return report file {d with message, offset := some g.offset} (some y)

private def named (o : Output) (ds : List Decl) (d : Diagnostic)
    (name msg : String) : Json :=
  let pos := (ds.find? (·.name == name)).map Decl.offset
  report o.file {d with message := msg, offset := pos} (some (Linked.qualify o.file name))

private def declarations (image : Image) (o : Output) (d : Diagnostic)
    (ds : List Decl) (exports : Table) : Json := Id.run do
  let selected := image.api.filter (·.subpath == o.subpath)
  if d.code == "missing-export" || d.code == "unexpected-export" then
    let lost := selected.filterMap fun a =>
      if (exports.lookup a.name).isNone then some a.name else none
    let extra := exports.filter fun (name,_) => !selected.any (·.name == name)
    let msg := (if lost.isEmpty then "" else "Missing export " ++ String.intercalate ", " lost) ++
      (if lost.isEmpty || extra.isEmpty then "" else ". ") ++
      (if extra.isEmpty then "" else "Unexpected export " ++ String.intercalate ", " (extra.map Prod.fst))
    if !msg.isEmpty then
      if let (_,id) :: _ := extra then return named o ds d id msg
      return report o.file {d with message := msg}
  if d.code == "call-site-mismatch" || d.code == "inconsistent-pairing" then
    -- Before a complete table exists, use only observed public bindings.
    -- A same-spelled private function is not evidence of a correspondence.
    let aliases := selected.filterMap fun a =>
      if a.target == d.message then (exports.lookup a.name).map (a.name,·) else none
    if let (first,id) :: rest := aliases then
      if let some (other,localId) := rest.find? (·.2 != id) then
        return named o ds d localId ("Exports " ++ first ++ " and " ++ other ++
          " both select " ++ d.message ++ " in the source but select different output functions")
      if d.code == "call-site-mismatch" then
        return named o ds d id ("Different number of calls in " ++ d.message ++
          " and " ++ Linked.qualify o.file id)
    let reason := if d.code == "call-site-mismatch" then "Different number of calls for "
      else "Conflicting output targets for "
    return report o.file {d with message := reason ++ d.message}
  if d.code == "unpaired-output" then
    if let some f := ds.find? (fun f => Linked.qualify o.file f.name == d.message) then
      return named o ds d f.name ("Multiple source functions would map to " ++ d.message)
  if d.code == "function-count" then
    return report o.file {d with message := "Expected " ++ toString image.graph.program.length ++
      " declarations, found " ++ toString ds.length}
  if let some pos := d.offset then
    if let some f := ds.reverse.find? (·.offset ≤ pos) then
      return report o.file d (some (Linked.qualify o.file f.name))
  return report o.file d

private def failure (image : Image) (o : Output) (d : Diagnostic) : Json := Id.run do
  if d.code == "program-mismatch" || d.code == "contract-mismatch" then
    if let .ok pairs := Pairing.infer image o.subpath o.file o.source then
      if let .ok bundle := Bridge.emitted image o.file o.source pairs then
        if let some detail := body d o.file image.graph.program bundle.graph.program pairs true then
          return detail
  let .ok (ds,exports) := Emitted.declarations 0 (bytes o.source) | return report o.file d
  -- A type error can prevent assembly before the program comparison.
  -- Recover the qualified declarations for display, without running them.
  if d.code == "unsupported-type" && d.offset.isNone then
    if let .ok pairs := Pairing.infer image o.subpath o.file o.source then
      if let .ok program := ds.mapM (Bridge.attach image o.file pairs) then
        if let .ok (q,_) := Linked.compileUnit [] ⟨o.file,[],program,none⟩ then
          if let some detail := body d o.file image.graph.program q pairs false then return detail
  return declarations image o d ds exports

end Mismatch

def diagnose (image : Image) (text : String) : Json :=
  match align image text with
  | .ok _ => .null
  | .error d =>
    match readOutput text with
    | .error _ => Mismatch.report "" d
    | .ok o => Mismatch.failure image o d

end JsProof.Package
