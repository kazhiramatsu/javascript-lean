import Test262RegExpCompileSplitSetup

/-! Split performs construction before limit conversion. Only an actual
array completion can initialize the output variable. Every observation
uses ordinary Get on that stored identity and SameValue. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileSplit
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpCompileAlias (reference Read read put Put put_ok)
open RegExpMatch (resolve resolved Resolved)

def argument (h : World) (x : Site) : Mode → Bool
  | .getter => decide (x.limit = .undef)
  | .limit k _ => decide ((reference (bindings h) k).map Objects.Value.object = some x.limit)

def Argument (h : World) (x : Site) : Mode → Prop
  | .getter => x.limit = .undef
  | .limit k _ => ∃ i, Read (bindings h) k i ∧ x.limit = .object i

theorem evaluated (ok : argument h x m = true) : Argument h x m := by
  cases m with
  | getter => change x.limit = .undef;exact of_decide_eq_true ok
  | limit k n =>
    have equal : (reference (bindings h) k).map Objects.Value.object = some x.limit :=
      of_decide_eq_true ok
    cases found : reference (bindings h) k with
    | none => rw [found] at equal;cases equal
    | some i =>
      rw [found] at equal
      exact ⟨i,read found,(Option.some.inj equal).symm⟩

def inspect (h : World) (i : ObjectId) (g : Key × Datum) :=
  RegExpExecArguments.read h i g.1 g.2

theorem observations {goals : List (Key × Datum)} (ok : goals.all (inspect h i) = true) :
    ∀ g ∈ goals, RegExpExecArguments.Saw h i g.1 g.2 := by
  induction goals with
  | nil => intro _ no;cases no
  | cons g rest ih =>
    obtain ⟨hit,more⟩ := Bool.and_eq_true_iff.mp ok
    intro a found
    cases found with
    | head => exact RegExpExecArguments.saw hit
    | tail _ later => exact ih more a later

def run (p : Program) (x : Site) (h : World) : Option World := do
  if decide (reference (bindings h) p.name = some x.receiver) &&
      resolve h (RegExpProtocol.Kind.split.path x.receiver) && argument h x p.mode then
    let (.normal (.object i),t) ← RegExpSplit.run x.ops h (.object x.receiver)
      (.primitive (.text p.subject)) x.limit | none
    if decide (current t = some p.replacement) then
      let u ← put (bindings t) p.output .undef i
      if decide (reference u p.output = some i) && p.goals.all (inspect u.heap i) then
        some u.heap
      else none
    else none
  else none

def Ran (p : Program) (x : Site) (h done : World) :=
  Read (bindings h) p.name x.receiver ∧
  Resolved h (RegExpProtocol.Kind.split.path x.receiver) ∧ Argument h x p.mode ∧
  ∃ i t u, RegExpSplit.Applied x.ops h (.object x.receiver)
    (.primitive (.text p.subject)) x.limit (.normal (.object i),t) ∧
    RegExpSplit.Origin x.ops h (.object x.receiver)
    (.primitive (.text p.subject)) x.limit (.object i) t ∧
    current t = some p.replacement ∧ Put (bindings t) p.output .undef i u ∧
    Read u p.output i ∧ done = u.heap ∧
    ∀ g ∈ p.goals, RegExpExecArguments.Saw done i g.1 g.2

theorem ran (ok : run p x h = some w) : Ran p x h w := by
  unfold run at ok
  split at ok
  next route =>
    obtain ⟨base,arg⟩ := Bool.and_eq_true_iff.mp route
    obtain ⟨ref,method⟩ := Bool.and_eq_true_iff.mp base
    obtain ⟨⟨ans,t⟩,sent,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next i _ eq =>
      cases eq
      split at rest
      next changed =>
        obtain ⟨u,place,done⟩ := Assign.bind_some_iff.mp rest
        split at done
        next checks =>
          cases done
          obtain ⟨stored,all⟩ := Bool.and_eq_true_iff.mp checks
          have spec := RegExpSplit.run_iff.mp sent
          exact ⟨read (of_decide_eq_true ref),resolved method,evaluated arg,i,t,u,spec,
            RegExpSplit.origin spec,of_decide_eq_true changed,put_ok place,
            read (of_decide_eq_true stored),rfl,observations all⟩
        next => cases done
      next => cases rest
    next => cases rest
  next => cases ok

def check (p : Program) :=
  match setup p with
  | none => false
  | some (x,h) => (run p x h).isSome

def Verified (p : Program) := ∃ x h w, Ready p x h ∧ Ran p x h w

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next x h hit =>
    cases done : run p x h with
    | none => rw [done] at ok;cases ok
    | some w => exact ⟨x,h,w,ready hit,ran done⟩

end JsProof.Test262.RegExpCompileSplit
