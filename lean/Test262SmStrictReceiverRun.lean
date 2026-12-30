import Test262SmStrictReceiverProbe

/-!
Every successful observation is linked to a concrete receiver and returned value via Steps.each. Ordinary [[Set]] on the selected prototype precedes each visible property change. Checks cannot precede the declarations they depend on.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictReceiver
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


abbrev State := Scope × Store
def start : State := ({},initial)

def step (outer : Bool) (s : Scope) (h : Store) : Instruction → Option State
  | .declare f => do
    guard (!s.functions.contains f)
    pure ({s with functions := f::s.functions},h)
  | .object => do
    guard (!s.obj)
    pure ({s with obj := true},h)
  | .alias f => some ({s with aliases := f::s.aliases},h)
  | .put k f => do
    guard (s.functions.contains f)
    let (.normal true,t) ← Objects.set calls h k.proto (key f.name) (.object f.id) (.object k.proto) 3 | none
    pure (s,t)
  | .probe o => do pure (s,← inspect outer s h o)

inductive Step (outer : Bool) (s : Scope) (h : Store) : Instruction → State → Prop
  | declare : (!s.functions.contains f) = true →
      Step outer s h (.declare f) ({s with functions := f::s.functions},h)
  | obj : (!s.obj) = true → Step outer s h .object ({s with obj := true},h)
  | alias : Step outer s h (.alias f) ({s with aliases := f::s.aliases},h)
  | put : s.functions.contains f = true →
      Objects.Set calls h k.proto (key f.name) (.object f.id) (.object k.proto) 3 (.normal true,t) →
      Step outer s h (.put k f) (s,t)
  | probe : Checked outer s h o t y v → Step outer s h (.probe o) (s,t)

theorem stepped {outer s h i st} (ok : step outer s h i = some st) :
    Step outer s h i st := by
  cases i with
  | declare =>
    obtain ⟨_,fresh,ok⟩ := unpack ok
    cases ok
    exact .declare (guarded fresh)
  | object =>
    obtain ⟨_,fresh,ok⟩ := unpack ok
    cases ok
    exact .obj (guarded fresh)
  | alias => cases ok;exact .alias
  | put =>
    obtain ⟨_,ready,ok⟩ := unpack ok
    obtain ⟨⟨r,u⟩,set,ok⟩ := unpack ok
    cases r with
    | normal b =>
      cases b <;> cases ok
      exact .put (guarded ready) (set_iff.mpr set)
    | _ => cases ok
  | probe =>
    obtain ⟨_,observed,ok⟩ := unpack ok
    cases ok
    obtain ⟨_,_,proof⟩ := checked observed
    exact .probe proof

def run (outer : Bool) : Program → State → Option State
  | [],st => some st
  | i::is,(s,h) => (step outer s h i).bind (run outer is)

inductive Steps (outer : Bool) : Program → State → State → Prop
  | done : Steps outer [] st st
  | next : Step outer s h i u → Steps outer is u t → Steps outer (i::is) (s,h) t

theorem steps {outer p st t} (ok : run outer p st = some t) : Steps outer p st t := by
  induction p generalizing st with
  | nil => cases ok;exact .done
  | cons i is ih =>
    obtain ⟨s,h⟩ := st
    obtain ⟨_,a,b⟩ := unpack ok
    exact .next (stepped a) (ih b)

theorem Steps.each {outer p st t} (ok : Steps outer p st t) {o} (seen : Instruction.probe o ∈ p) :
    ∃ s h u y v, Checked outer s h o u y v := by
  induction ok with
  | done => cases seen
  | next a _ ih =>
    cases seen with
    | head => cases a with | probe proof => exact ⟨_,_,_,_,_,proof⟩
    | tail _ later => exact ih later

def isProbe : Instruction → Bool
  | .probe _ => true
  | _ => false

def approved (outer : Bool) (p : Program) := p.any isProbe && (run outer p start).isSome

def Runs (outer : Bool) (p : Program) :=
  p.any isProbe = true ∧ ∃ t, run outer p start = some t ∧ Steps outer p start t

theorem approved_iff {outer p} : approved outer p = true ↔ Runs outer p := by
  rw [approved,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨any,ok⟩
    cases d : run outer p start with
    | none => rw [d] at ok;cases ok
    | some t => exact ⟨any,t,d,steps d⟩
  · rintro ⟨any,t,d,_⟩
    rw [d]
    exact ⟨any,rfl⟩

end JsProof.Test262.SmStrictReceiver
