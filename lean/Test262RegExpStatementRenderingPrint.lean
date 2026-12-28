import ObjectRegExpQuotation
import Test262RegExpStatementRenderingEngine

/-! ECMA-262 (2025) §22.2.6.13.1. The comparison concerns a
literal digit and no flags or just g. Two spellings satisfy the
same checked literal grammar and compile to the very same machine.
An implementation chooses a spelling through its renderer. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpStatementRendering
open Objects
open Values (Text)
open RegExpContext (Literal)
open RegExpDisplay (Render Original)
open RegExpQuotation (wrap Implementation Admitted)
open RegExpFault (ascii)

def original (p : RegExpStatement.Program) : Original := ⟨p.pattern.pattern,p.pattern.code⟩
def direct : Render := fun x => x.pattern
def hex : Render := fun x => [92,120,51] ++ x.pattern

def compile (program : Text) : Option Literal := do
  let chars ← ascii program
  let [⟨.word token,0,false⟩] ← RegExpScan.scan 0 false [] chars.length chars | none
  RegExpModifier.compile (← RegExpModifier.spelling token)

def policy (render : Render) : Implementation Literal := ⟨render,compile⟩

def valid (render : Render) (x : Original) (q : Literal) :=
  let m := policy render
  (Strings.allowed (m.render x) && Strings.allowed (m.program x)) &&
    decide (m.parse (m.program x) = some q)

theorem admitted (ok : valid r x q = true) : Admitted Eq (policy r) x q q := by
  obtain ⟨size,parsed⟩ := Bool.and_eq_true_iff.mp ok
  exact RegExpQuotation.admitted Eq _ _ rfl size (of_decide_eq_true parsed)

def accepts (render : Render) (x : Original) (wanted : Text) :=
  wrap (render x) x.flags = wanted

structure Choices (x : Original) (q : Literal) (wanted : Text) : Prop where
  same : Admitted Eq (policy direct) x q q
  other : Admitted Eq (policy hex) x q q
  succeeds : accepts direct x wanted
  fails : ¬accepts hex x wanted
  iff_source : ∀ render, accepts render x wanted ↔ render x = x.pattern

theorem cancel_suffix {a b suffix : Text} (hit : a ++ suffix = b ++ suffix) : a = b := by
  have len := congrArg List.length hit
  rw [List.length_append,List.length_append] at len
  have size := Nat.add_right_cancel len
  clear len
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => cases size
  | cons c cs ih => cases b with
    | nil => cases size
    | cons d ds =>
      obtain ⟨rfl,tail⟩ := List.cons.inj hit
      exact congrArg (List.cons c) (ih tail (Nat.succ.inj size))

theorem choices (a : valid direct x q = true) (b : valid hex x q = true)
    (yes : wrap x.pattern x.flags = wanted) (no : wrap (hex x) x.flags ≠ wanted) :
    Choices x q wanted := by
  refine ⟨admitted a,admitted b,yes,no,?_⟩
  intro render
  rw [← yes]
  change (47 :: (render x ++ 47 :: x.flags)) = (47 :: (x.pattern ++ 47 :: x.flags)) ↔ _
  constructor
  · intro hit
    exact cancel_suffix (List.cons.inj hit).2
  · intro hit
    rw [hit]

theorem same_search (ok : Choices x q text) (s : Text) (initial : Values.Number) :
    ((policy direct).parse ((policy direct).program x)).map
        (fun p => p.rule.search s initial) =
    ((policy hex).parse ((policy hex).program x)).map (fun p => p.rule.search s initial) := by
  rw [ok.same.parsed,ok.other.parsed]

end JsProof.Test262.RegExpStatementRendering
