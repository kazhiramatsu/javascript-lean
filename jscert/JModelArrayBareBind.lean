import Test262ArrayBareStage
import FlowLinear
import FlowSeries

/-!
Script declarations are performed before any getter is installed.
Only an existing uninitialized var property gives the duplicate branch.
The installer threads its current object and next getter ID through
every key. Neither loop can silently skip a failed operation.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BareArray
open Objects ArrayBare
open Objects.TopLevel (Env varProperty)
open Flow.Linear (Code machine)
variable {W A : Type} {s t : W} {e u : Env} {mode : Bool}
  {k : Key} {ks : List Key} {o z : Object} {i j : Nat}

def Replay (step : A → Code W Unit) (xs : List A) (s t : W) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile step xs) s)
      (Flow.VM.start (.done ()) t)

theorem empty {step : A → Code W Unit} : Replay step [] s t ↔ s = t :=
  Flow.VM.execution_iff.trans Flow.Series.empty

theorem cons {step : A → Code W Unit} {x : A} {xs : List A} :
    Replay step (x::xs) s t ↔ ∃ a, Flow.Runs machine (step x) s () a ∧ Replay step xs a t :=
  (Flow.VM.execution_iff.trans Flow.Series.cons).trans
    (exists_congr fun _ => and_congr Iff.rfl Flow.VM.execution_iff.symm)

theorem append {step : A → Code W Unit} {xs ys : List A} :
    Replay step (xs ++ ys) s t ↔ ∃ a, Replay step xs s a ∧ Replay step ys a t :=
  Flow.Series.trace_append

def hoist (mode : Bool) (k : Key) : Code Env Unit :=
  .read fun e =>
    match e.declare (.script mode) k .variable with
    | some u => .write u (.done ())
    | none => if e.target.own k = some (varProperty .undef) then .done ()
      else .blocked "global var declaration rejected"

theorem repeated (existsKey : e.target.own k = some (varProperty .undef)) :
    e.declare (.script mode) k .variable = none := by
  rw [TopLevel.Env.declare,existsKey]
  cases TopLevel.find k e.locals <;> rfl

theorem hoisted : Flow.Runs machine (hoist mode k) e () u ↔
    e.declare (.script mode) k .variable = some u ∨
    (e.target.own k = some (varProperty .undef) ∧ e = u) := by
  rw [hoist,Flow.Runs.read_iff]
  cases decl : e.declare (.script mode) k .variable with
  | some next =>
    rw [Flow.Runs.write_iff,Flow.Runs.done_iff,and_iff_right rfl]
    constructor
    · exact fun eq => .inl (congrArg some eq)
    · rintro (eq|⟨own,_⟩)
      · exact Option.some.inj eq
      · cases decl.symm.trans (repeated own)
  | none =>
    dsimp only
    by_cases own : e.target.own k = some (varProperty .undef)
    · rw [ite_eq_left own,Flow.Runs.done_iff,and_iff_right rfl]
      exact ⟨fun eq => .inr ⟨own,eq⟩,fun h => h.elim (by intro eq; cases eq) And.right⟩
    · rw [ite_eq_right own]
      constructor
      · intro bad; cases bad
      · rintro (eq|⟨bad,_⟩)
        · cases eq
        · exact False.elim (own bad)

theorem hoist_iff : Replay (hoist mode) ks e u ↔ Hoisted mode e ks u := by
  induction ks generalizing e with
  | nil =>
    rw [empty]
    exact ⟨fun eq => eq ▸ .done,fun ran => by cases ran; rfl⟩
  | cons k ks ih =>
    rw [cons]
    constructor
    · rintro ⟨mid,head,tail⟩
      rcases hoisted.mp head with created | ⟨same,rfl⟩
      · exact .next created (ih.mp tail)
      · exact .repeatKey same (ih.mp tail)
    · intro done
      cases done with
      | next declared more => exact ⟨_,hoisted.mpr (.inl declared),ih.mpr more⟩
      | repeatKey own more => exact ⟨_,hoisted.mpr (.inr ⟨own,rfl⟩),ih.mpr more⟩

def install (k : Key) : Code Guards.State Unit :=
  .read fun current => Flow.Linear.fetch (Properties.define current.1 k (getter current.2))
    fun next => .write (next,current.2+1) (.done ())

theorem install_iff :
    Flow.Runs machine (install k) (o,i) () (z,j) ↔
      Properties.Applied o k (getter i) z ∧ i+1 = j := by
  rw [Flow.Linear.runs_iff,install,Flow.Linear.effect,← Properties.define_iff]
  dsimp only
  cases Properties.define o k (getter i) with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
  | some next =>
    rw [Flow.Linear.fetch,Flow.Linear.effect,Flow.Linear.effect,Option.some.injEq,Prod.mk.injEq,
      and_iff_right rfl,Prod.mk.injEq,Option.some.injEq]

theorem installed_iff :
    Replay install ks (o,i) (z,j) ↔ Installed o i ks z ∧ i+ks.length = j := by
  induction ks generalizing o i with
  | nil =>
    rw [empty,Prod.mk.injEq,List.length_nil,Nat.add_zero]
    exact and_congr ⟨fun eq => eq ▸ .done,fun ran => by cases ran; rfl⟩ Iff.rfl
  | cons k ks ih =>
    rw [cons,List.length_cons,Nat.add_succ,← Nat.succ_add]
    constructor
    · rintro ⟨⟨u,f⟩,head,tail⟩
      obtain ⟨put,rfl⟩ := install_iff.mp head
      obtain ⟨steps,equal⟩ := ih.mp tail
      exact ⟨.next put steps,equal⟩
    · rintro ⟨all,eq⟩
      cases all with
      | next put more => exact ⟨(_,_),install_iff.mpr ⟨put,rfl⟩,ih.mpr ⟨more,eq⟩⟩

end JsProof.JSCert.Registered.BareArray
