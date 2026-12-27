import Test262IntrinsicIntegrityRules

/-!
A successful comparison binds the actual check result. A global alias takes
an ordinary property write before the operation, preserving extensibility even
when the global itself is the subject of the query.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicIntegrity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntrinsicOwn (HasSlot slot Published Reads publish)
open Objects.Integrity (ordinary)

variable {S : Type} {h t : Heap S} {gl : ObjectId} {k : Key} {v : V}

theorem still_open (start : Open h gl) (declared : HasSlot h gl k (slot .undef))
    (pub : Published h t gl k v) : Open t gl := by
  obtain ⟨o,node,isOpen⟩ := start
  obtain ⟨obj,here,own⟩ := declared
  have same := Option.some.inj (here.symm.trans node)
  subst obj
  let call : Calls S := fun _ _ _ h => (.typeError,h)
  have writes : Objects.Set call h gl k v (.object gl) 1
      (.normal true,h.setNode gl (o.put k (slot v))) :=
    ⟨_,Search.own node own,Objects.Write.data (WriteData.replace node own)⟩
  have equal := Option.some.inj
    ((set_iff.mp (pub.writes call)).symm.trans (set_iff.mp writes))
  have update := congrArg Prod.snd equal
  change t = h.setNode gl (o.put k (slot v)) at update
  rw [update]
  exact ⟨_,Heap.node_setNode node _,isOpen⟩

def Declared (h : Heap S) (gl : ObjectId) (use : Use) : Prop :=
  ∀ x, use.binding = some x → HasSlot h gl (key x) (slot .undef)

inductive Ran (h : Heap S) (gl : ObjectId) (api : API) (v : V) : Use → Prop where
  | truth : api.exec ordinary h v = some (.normal (flag (!neg)),h) → Ran h gl api v (.truth neg)
  | same : api.exec ordinary h v = some (.normal (flag b),h) → Ran h gl api v (.same b)
  | alias : v = .object gl → Published h finalState gl (key x) v → Reads finalState gl (key x) v →
      api.exec ordinary finalState v = some (.normal (flag (!neg)),finalState) → Ran h gl api v (.alias x neg)
  | store : api.exec ordinary h v = some (.normal (flag b),h) →
      Published h finalState gl (key x) (flag b) → Reads finalState gl (key x) (flag b) →
      Ran h gl api v (.store x b)

def Program.Executes (p : Program) : Prop :=
  ∀ (T : Type) (s : Heap T) (global : ObjectId) (x : V),
    Resolved s global p.subject x → Live s x → Declared s global p.use →
      Ran s global p.api x p.use

def Program.Success (p : Program) : Prop :=
  p.admissible = true ∧ p.answer = p.use.expected ∧ p.Executes

variable {p : Program}

theorem alias_global {x neg} (admitted : p.admissible = true)
    (use : p.use = .alias x neg) : p.subject = .global := by
  have allowed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp admitted).1).2
  rw [use] at allowed
  cases shape : p.subject <;> rw [shape] at allowed <;> first | rfl | cases allowed

theorem executes (admitted : p.admissible = true) (answer : p.answer = p.use.expected) :
    p.Executes := by
  intro T s global v resolved live declared
  have run := resolved.executed live p.api
  rw [← Program.answer,answer] at run
  cases use : p.use with
  | truth neg => rw [use] at run; exact .truth run
  | same b => rw [use] at run; exact .same run
  | store x b =>
    rw [use] at run declared
    obtain ⟨t,pub⟩ := publish (declared x rfl) (flag b)
    exact .store run pub pub.ready.read
  | alias x neg =>
    have subject := alias_global admitted use
    rw [subject] at resolved
    rw [Program.answer,subject,use] at answer
    rw [use] at declared
    cases resolved
    obtain ⟨t,pub⟩ := publish (declared x rfl) (.object global)
    have post := (still_open live (declared x rfl) pub).executed p.api
    change p.api.answer true = !neg at answer
    rw [answer] at post
    exact .alias rfl pub pub.ready.read post

theorem check_iff : p.check = true ↔ p.Success := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · rintro ⟨admitted,same⟩
    exact ⟨admitted,of_decide_eq_true same,executes admitted (of_decide_eq_true same)⟩
  · rintro ⟨ok,answer,_⟩
    exact ⟨ok,decide_eq_true answer⟩
end JsProof.Test262.IntrinsicIntegrity
