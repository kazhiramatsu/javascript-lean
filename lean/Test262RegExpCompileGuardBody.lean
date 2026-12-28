import Test262RegExpCompileGuardValue

/-! Extracted calls pass the supplied this value unchanged. With
a branded receiver and self-pattern, a supplied non-undefined flags
value causes an immediate TypeError, even for another object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileGuard
open Objects
open RegExpRecompile (Machine runtime Expect)
open Objects.RegExpRecompile (Compiled compile compiled_iff)
open RegExpMatch (Resolved resolve resolved)

theorem unbranded {m t : Machine} (arg : Operand m x v t) (p f : Objects.Value) :
    compile runtime t v p f = some (.typeError,t) :=
  compiled_iff.mpr (.missing arg.unbranded)

theorem extra {m t : Machine} (arg : Operand m x v t) (held : m.slots i = some p)
    (defined : v ≠ .undef) :
    compile runtime t (.object i) (.object i) v = some (.typeError,t) := by
  have slot : t.slots i = some p := by rw [arg.preserves.1,held]
  have brand : Objects.RegExpRecompile.require t (.object i) = some i := by
    rw [Objects.RegExpRecompile.require,slot];rfl
  exact compiled_iff.mpr (.branded brand (.denied (p := p) slot defined))

def attempt (m : Machine) (i : ObjectId) (v : Objects.Value) :
    Site → Option (Objects.RegExpRecompile.Reply RegExpCell.Rule StringScripts.State)
  | .borrowed .. => compile runtime m v .undef .undef
  | .bound .. => compile runtime m (.object i) (.object i) v

inductive Attempt (m : Machine) (i : ObjectId) (v : Objects.Value)
    (goal : Expect) (t : Machine) : Site → Prop where
  | borrowed : Compiled runtime m v .undef .undef (goal.exit i,t) →
      Attempt m i v goal t (.borrowed name sym)
  | bound : Compiled runtime m (.object i) (.object i) v (goal.exit i,t) →
      Attempt m i v goal t (.bound name source)

theorem attempted (ok : attempt m i v site = some (goal.exit i,t)) :
    Attempt m i v goal t site := by
  cases site with
  | borrowed => exact .borrowed (compiled_iff.mp ok)
  | bound => exact .bound (compiled_iff.mp ok)

def assertThrows (site : Site) (i : ObjectId) (m : Machine) (goal : Expect) (x : Input) :
    Option Machine := do
  if resolve m.heap goal.path && resolve m.heap (access i site) then
    let (v,t) ← operand m x
    let (result,u) ← attempt t i v site
    if result = goal.exit i then some u else none
  else none

def Asserted (site : Site) (i : ObjectId) (m : Machine) (goal : Expect)
    (x : Input) (u : Machine) :=
  Resolved m.heap goal.path ∧ Resolved m.heap (access i site) ∧
    ∃ v t, Operand m x v t ∧ Attempt t i v goal u site

theorem asserted (ok : assertThrows site i m goal x = some u) : Asserted site i m goal x u := by
  unfold assertThrows at ok
  split at ok
  next paths =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp paths
    obtain ⟨⟨v,t⟩,arg,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨result,w⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next eq =>
      cases done
      rw [eq] at ran
      exact ⟨resolved a,resolved b,v,t,evaluated arg,attempted ran⟩
    next => cases done
  next => cases ok

inductive Command where
  | typeof (text : Values.Text)
  | throws (goal : Expect) (x : Input)
  | given (n : Nat)
  | index (n : Nat)
  deriving Lean.ToExpr

def step (site : Site) (i : ObjectId) (m : Machine) : Command → Option Machine
  | .typeof text => if resolve m.heap (typePath site) && decide (text = functionName) then
      some m else none
  | .throws goal x => assertThrows site i m goal x
  | .given n => RegExpRecompile.step site.name i m (.action (.position n))
  | .index n => RegExpRecompile.step site.name i m (.action (.inspect (.index n)))

inductive Step (site : Site) (i : ObjectId) (m : Machine) : Command → Machine → Prop where
  | typeof : Resolved m.heap (typePath site) → Step site i m (.typeof functionName) m
  | throws : Asserted site i m goal x t → Step site i m (.throws goal x) t
  | given : RegExpRecompile.Step site.name i m (.action (.position n)) t →
      Step site i m (.given n) t
  | index : RegExpRecompile.Step site.name i m (.action (.inspect (.index n))) t →
      Step site i m (.index n) t

theorem stepped (ok : step site i m c = some t) : Step site i m c t := by
  cases c with
  | typeof =>
    rw [step] at ok
    split at ok
    next hit =>
      cases ok
      obtain ⟨path,eq⟩ := Bool.and_eq_true_iff.mp hit
      rw [of_decide_eq_true eq]
      exact .typeof (resolved path)
    next => cases ok
  | throws => exact .throws (asserted ok)
  | given => exact .given (RegExpRecompile.stepped ok)
  | index => exact .index (RegExpRecompile.stepped ok)

end JsProof.Test262.RegExpCompileGuard
