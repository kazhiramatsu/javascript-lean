import Test262SpeciesExpr

/-! All names, descriptors, method choices, assertions and the optional
host allocation are read from the script tokens. The host profile
corresponds to exactly one explicit createRealm call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.SpeciesScripts
open Objects

namespace Parser

def method : String → Option Method
  | "map" => some .map
  | "filter" => some .filter
  | "flat" => some .flat
  | "flatMap" => some .flatMap
  | _ => none

private def closing : Tokens → Option Tokens
  | .rp :: .semi :: tail => some tail
  | _ => none

private def args (receiver : Reference) (borrowed : Bool) (m : Method) : Reader Call := fun xs => do
  match m with
  | .flat =>
    let rest ← if borrowed then
      match xs with
      | .comma :: .decimal 1 :: more => pure more
      | other => pure other
    else
      match xs with
      | .decimal 1 :: more => pure more
      | other => pure other
    return (⟨m,receiver,borrowed,none⟩,← closing rest)
  | _ =>
    let rest ← if borrowed then
      match xs with
      | .comma :: more => pure more
      | _ => none
    else pure xs
    let (cb,more) ← atom rest
    return (⟨m,receiver,borrowed,some cb⟩,← closing more)

def call : Reader Call
  | .word "Array" :: .dot :: .word "prototype" :: .dot :: .word m ::
      .dot :: .word "call" :: .lp :: xs => do
    let (r,more) ← reference xs
    args r true (← method m) more
  | xs => do
    let (r,.dot :: .word m :: .lp :: more) ← reference xs | none
    args r false (← method m) more

private def kind : String → Option Fault
  | "Test262Error" => some .harness
  | "TypeError" => some .typeError
  | "RangeError" => some .range
  | _ => none

private def observe : Reader Observation
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: .word target ::
      .rp :: .comma :: more => do
    guard (name target)
    let (ref,.dot :: .word "prototype" :: tail) ← reference more | none
    return (.proto target ref,tail)
  | .word "typeof" :: .word "Array" :: .dot :: .word "prototype" :: .dot ::
      .word m :: .comma :: .text expected :: tail => do
    guard (expected == Assignments.ascii "function")
    return (.builtin (← method m),tail)
  | .word id :: .dot :: .word "length" :: .comma :: more => do
    guard (name id)
    let (v,tail) ← SearchScripts.Parser.scalar more
    return (.length id v,tail)
  | .word id :: .comma :: more => do
    guard (name id)
    let (v,tail) ← SearchScripts.Parser.scalar more
    return (.same id v,tail)
  | _ => none

private def assertion : Reader Statement
  | .dot :: .word "throws" :: .lp :: .word fault :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (c,.rc :: tail) ← call xs | none
    return (.throws (← kind fault) c,← AccessorScripts.Parser.endAssertion tail)
  | .dot :: .word "sameValue" :: .lp :: xs => do
    let (obs,tail) ← observe xs
    return (.assertValue obs,← AccessorScripts.Parser.endAssertion tail)
  | .lp :: .word "Array" :: .dot :: .word "isArray" :: .lp :: .word id :: .rp :: tail => do
    guard (name id)
    return (.assertValue (.array id),← AccessorScripts.Parser.endAssertion tail)
  | _ => none

private def binding (fresh : Bool) (id : String) : Reader Statement := fun xs => do
  guard (name id)
  if let some (c,tail) := call xs then return (.invoke fresh id c,tail)
  let (value,.semi :: tail) ← (if fresh then initialValue xs else atom xs) | none
  return (.assign fresh id value,tail)

private def property : Reader Objects.Key
  | .text key :: more => do
    guard (key == Assignments.ascii "constructor")
    return (Objects.ArraySpecies.ctorKey,more)
  | .word "Symbol" :: .dot :: .word "species" :: more =>
    some (Objects.ArraySpecies.speciesKey,more)
  | _ => none

private def definition : Reader Statement := fun xs => do
  let (target,.comma :: rest) ← reference xs | none
  let (key,.comma :: args) ← property rest | none
  let (init,.rp :: .semi :: tail) ← atom args | none
  match init with
  | .descriptor _ | .named _ => return (.define target key init,tail)
  | _ => none

def statement : Reader Statement
  | .word "var" :: .word id :: .gt :: xs => binding true id xs
  | .word "var" :: .word id :: .semi :: tail => do
    guard (name id)
    return (.assign true id (.scalar (.constant .undef)),tail)
  | .word "assert" :: xs => assertion xs
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => definition xs
  | .word id :: .gt :: xs => binding false id xs
  | .word id :: .dot :: .word "revoke" :: .lp :: .rp :: .semi :: tail => do
    guard (name id)
    return (.revoke id,tail)
  | .word id :: .dot :: .word "constructor" :: .gt :: xs => do
    guard (name id)
    let (rhs,.semi :: tail) ← atom xs | none
    return (.write (.name id) Objects.ArraySpecies.ctorKey rhs,tail)
  | xs => do
    let (r,.lb :: .word "Symbol" :: .dot :: .word "species" :: .rb :: .gt :: more) ← reference xs | none
    let (rhs,.semi :: tail) ← atom more | none
    return (.write r Objects.ArraySpecies.speciesKey rhs,tail)

private def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements n tail)

def all (ts : Lex.Tokens) := statements ts.length (ts.map Lex.Token.kind)

end Parser

def parse (cross : Bool) (ts : Lex.Tokens) : Option (List Statement) := do
  let ss ← Parser.all ts
  guard (admitted cross ss)
  return ss

theorem admitted_source {cross : Bool} {ts : Lex.Tokens} {ss : List Statement}
    (ok : parse cross ts = some ss) : admitted cross ss = true := by
  obtain ⟨items,_,rest⟩ := Assign.bind_some_iff.mp ok
  cases closed : admitted cross items with
  | false => rw [closed] at rest; cases rest
  | true => rw [closed] at rest; cases rest; exact closed

theorem exclusive {ts : Lex.Tokens} {ss : List Statement} (ok : parse true ts = some ss) :
    parse false ts = none := by
  obtain ⟨items,raw,rest⟩ := Assign.bind_some_iff.mp ok
  cases closed : admitted true items with
  | false => rw [closed] at rest; cases rest
  | true => rw [parse,raw]; dsimp only [Bind.bind,Option.bind];rw [disjoint closed]; rfl

end JsProof.Test262.SpeciesScripts
