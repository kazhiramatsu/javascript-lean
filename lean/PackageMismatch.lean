import PackageAlignment

/-! Human-facing details for a failed alignment. The original result of
    align is authoritative. Neither structural hints nor bounded executions
    below are used to decide whether two modules correspond. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Package
open Lean (Json toJson)

namespace Mismatch
open PackageRename (Table freshLocal sameExprAt sameFunction)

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

-- Identifiers and calls carry their own source offsets. When a literal
-- or operator differs, use the surrounding return expression or, in an
-- initializer, the local binding that owns it.
private structure Change where
  why : String
  left : Option Nat := none
  right : Option Nat := none
  returned : Bool := true

private def point : Expr → Option Nat
  | .var _ i | .call _ i _ | .bind _ i _ _ => some i
  | _ => none

private def nameFor (locals : Table) (x : String) : String :=
  match locals.lookup x with
  | some y => "variable " ++ y ++ (if x == y then "" else " (source " ++ x ++ ")")
  | none => "a binding for " ++ x

-- Follow the same lexical scopes as sameBody. A declaration is not
-- visible in its own initializer, even if the emitted spelling changes.
private def difference (names : Table) : Nat → Table → Expr → Expr → Change
  | 0, _, _, _ => { why := "different nested expressions", returned := false }
  | n+1, locals, .bind x i a b, .bind y j c d =>
    if !freshLocal locals x y then
      { why := "the local binding " ++ y ++ " would capture an earlier binding",
        left := some i, right := some j }
    else if !sameExprAt names locals a c then
      let diff := difference names n locals a c
      { diff with left := some (diff.left.getD i), right := some (diff.right.getD j) }
    else difference names n ((x,y) :: locals) b d
  | _+1, locals, .var x i, .var y j =>
    { why := "expected " ++ nameFor locals x ++ ", found variable " ++ y,
      left := some i, right := some j }
  | n+1, locals, a, b =>
    let (x,xs) := parts names a
    let (y,ys) := parts [] b
    if x != y then
      { why := "expected " ++ x ++ ", found " ++ y, left := point a, right := point b }
    else if xs.length != ys.length then
      { why := x ++ " expected " ++ toString xs.length ++ " arguments, found " ++ toString ys.length,
        left := point a, right := point b }
    else match (xs.zip ys).find? (fun (l,r) => !sameExprAt names locals l r) with
      | some (l,r) => difference names n locals l r
      | none => { why := "different expressions", returned := false }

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
    let diff : Change ←
      if f.params.length != g.params.length then
        some { why := "expected " ++ toString f.params.length ++ " parameters, found " ++
          toString g.params.length, returned := false }
      else if !sameFunction names f g then
        some (difference names 256 (f.params.zip g.params) f.body g.body)
      else if !Bridge.sameSpec f g then some { why := "different contracts", returned := false }
      else none
    let detail := if runnable then exampleOf p q f g else ""
    let summary := "Comparing " ++ x ++ " with " ++ y ++ ", " ++ diff.why ++ detail
    let message := if runnable then summary else d.message ++ ". " ++ summary
    let hints := Json.mkObj [
      ("source",.str x), ("declaration",toJson f.offset), ("useReturn",.bool diff.returned),
      ("sourceToken",toJson diff.left), ("outputToken",toJson diff.right)]
    return (report file {d with message, offset := some g.offset} (some y)).setObjVal! "comparison" hints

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
        let data := named o ds d id ("Different number of calls in " ++ d.message ++
          " and " ++ Linked.qualify o.file id)
        if let some f := lookup image.graph.program d.message then
          if let some g := ds.find? (·.name == id) then
            -- The source and output use independent declaration offsets.
            -- A local initializer can contain the missing call.
            let direct := match f.body, g.body with
              | .bind .., _ | _, .bind .. => false
              | _, _ => true
            return data.setObjVal! "comparison" (Json.mkObj [
              ("source",.str f.name), ("declaration",toJson f.offset), ("useReturn",.bool direct)])
        return data
    let reason := if d.code == "call-site-mismatch" then "Different number of calls for "
      else "Conflicting output targets for "
    return report o.file {d with message := reason ++ d.message}
  if d.code == "unpaired-output" then
    if let some f := ds.find? (fun f => Linked.qualify o.file f.name == d.message) then
      return named o ds d f.name ("Multiple source functions would map to " ++ d.message)
  if d.code == "unmatched-output" then
    if let some f := ds.find? (fun f => Linked.qualify o.file f.name == d.message) then
      return named o ds d f.name ("No corresponding declaration found for " ++ d.message)
  if d.code == "function-count" then
    return report o.file {d with message := "The package has " ++ toString image.graph.program.length ++
      " declarations, but the output has " ++ toString ds.length}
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
