import Test262RegExpCallback

/-! Install a fresh exec on an already prepared matcher. The
replacement retains its own identity. A fresh empty array returned
by exec has no own index zero, and remains an object result. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCallback
open Objects
open StringScripts (World getter proto)
open RegExpMatchReject (put written)
open StringMatchIterator (builtinExec)
open RegExpIterator (functionPrototype)

def overrideAt (c : Context) (h : World) (act : Action) : Option (Context × World) := do
  let (exec,t) := allocate h
  if exec = c.fn ∨ exec = builtinExec then none
  else
    let u ← put t c.rx RegExpExec.execKey (.object exec)
    return ({c with prior := install c.prior exec act},u)

def Overridden (c : Context) (h : World) (act : Action) (z : Context) (u : World) :=
  ∃ exec t, allocate h = (exec,t) ∧ h.node exec = none ∧ ¬(exec = c.fn ∨ exec = builtinExec) ∧
    Objects.Set getter t c.rx RegExpExec.execKey (.object exec) (.object c.rx) 3 (.normal true,u) ∧
    z = {c with prior := install c.prior exec act}

theorem overridden (ok : overrideAt c h act = some (z,u)) : Overridden c h act z u := by
  rw [overrideAt] at ok
  dsimp only at ok
  split at ok
  next => cases ok
  next ne =>
    obtain ⟨t,set,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨_,_,rfl,h.allocate_fresh (proto functionPrototype),ne,written set,rfl⟩

theorem distinct {exec : ObjectId} (ne : exec ≠ fn) (prior : Library) (act replace : Action)
    (h : World) (self args) :
    let ops := (install (install prior exec act) fn replace).exec.strings.conversion
    dynamic h (.object exec) = false →
    ops.call h (.object exec) self args = act h self args := by
  intro ops old
  have unequal : Objects.Value.object exec ≠ .object fn := by
    intro heq
    cases heq
    exact ne rfl
  change (if Objects.Value.object exec = .object fn then _ else
    if dynamic h (.object exec) then _ else _) = _
  rw [ite_eq_right unequal,old]
  exact (dispatch prior exec act h self args).2

def empty : Action := fun h _ _ =>
  let (i,t) := Objects.RegExpMatches.allocate RegExpSteps.ops.arrayPrototype h
  some (.normal (.object i),t)

theorem empty_array (ok : empty h self args = some out) :
    ∃ i t, out = (.normal (.object i),t) ∧ h.node i = none ∧
      t.node i = some (Arrays.build (some RegExpSteps.ops.arrayPrototype) 0 []) ∧
      t.extra = h.extra := by
  cases ok
  exact ⟨_,_,rfl,h.allocate_fresh (Arrays.build (some RegExpSteps.ops.arrayPrototype) 0 []),
    (Objects.RegExpMatches.fresh _ h).1,rfl⟩

end JsProof.Test262.RegExpCallback
