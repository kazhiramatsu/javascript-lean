import Test262RegExpCompileFlagsEntry

/-! Each observed text is obtained by reading the new receiver's inherited
flags getter. The expected string is consulted only after the read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileFlags
open Objects
open Values (Text)
open RegExpRecompile (Machine method ports ReadsFlags readsFlags codes)
open Objects.RegExpRecompile (Compiled require write write_iff)

structure Step where
  pattern : Text
  flags : Text
  expected : Text
  deriving Lean.ToExpr

def step (i : ObjectId) (m : Machine) (a : Step) : Option Machine := do
  if (method i).check m.heap && (m.slots i).isSome then
    let p ← derive a.pattern a.flags
    let (c,t) ← write engine m i ⟨a.pattern,a.flags,p⟩
    if decide (c = .returned i) && ports t i &&
        decide (codes ⟨a.pattern,a.flags⟩ = a.expected) then some t else none
  else none

structure Readback (i : ObjectId) (m : Machine) (a : Step) (t : Machine) : Prop where
  direct : (method i).Read m.heap
  compiled : Compiled engine m (.object i) (.primitive (.text a.pattern))
    (.primitive (.text a.flags)) (.returned i,t)
  slot : t.slots i = some ⟨a.pattern,a.flags,.units (rule a.flags)⟩
  accepted : RegExpSpelling.Compiles a.flags
  getter : ReadsFlags t i ⟨a.pattern,a.flags⟩
  actual : codes ⟨a.pattern,a.flags⟩ = a.expected

theorem readback (ok : step i m a = some t) : Readback i m a t := by
  unfold step at ok
  split at ok
  next route =>
    obtain ⟨methodOk,branded⟩ := Bool.and_eq_true_iff.mp route
    have idOk : require m (.object i) = some i := by rw [require,branded];rfl
    obtain ⟨p,good,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,u⟩,update,last⟩ := Assign.bind_some_iff.mp next
    dsimp only at last
    split at last
    next checks =>
      cases last
      obtain ⟨both,eq⟩ := Bool.and_eq_true_iff.mp checks
      obtain ⟨yes,path⟩ := Bool.and_eq_true_iff.mp both
      have result : c = .returned i := of_decide_eq_true yes
      rw [result] at update
      have commit := write_iff.mp update
      have valid : engine.classify a.pattern a.flags = some (.valid p) := by
        change (derive _ _).map _ = _
        rw [good];rfl
      obtain ⟨_,accepted,same,_⟩ := epsilon good
      refine ⟨RegExpMatch.Lookup.read methodOk,
        .branded idOk (.convert rfl (.normal rfl (.normal rfl (.valid valid commit)))),
        ?_,accepted,readsFlags _ path,of_decide_eq_true eq⟩
      rw [← same];exact commit.committed.1
    next => cases last
  next => cases ok

structure Program where
  name : String
  literal : RegExpSetSite.Literal
  body : List Step
  deriving Lean.ToExpr

def run (i : ObjectId) : Machine → List Step → Option Machine
  | m,[] => some m
  | m,a::xs => do run i (← step i m a) xs

inductive Ran (i : ObjectId) : Machine → List Step → Machine → Prop where
  | nil : Ran i m [] m
  | cons : Readback i m a u → Ran i u xs t → Ran i m (a::xs) t

theorem ran (ok : run i m xs = some t) : Ran i m xs t := by
  induction xs generalizing m with
  | nil => cases ok;exact .nil
  | cons a xs ih =>
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (readback first) (ih rest)

def check (p : Program) :=
  match make p.literal with
  | none => false
  | some (i,m) => (run i m p.body).isSome

def Verified (p : Program) := ∃ i m t,
  Made p.literal i m ∧ Lexical p.name i ∧ Ran i m p.body t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next i m start =>
    cases done : run i m p.body with
    | none => rw [done] at ok;cases ok
    | some t => exact ⟨i,m,t,made start,lexical _ _,ran done⟩

end JsProof.Test262.RegExpCompileFlags
