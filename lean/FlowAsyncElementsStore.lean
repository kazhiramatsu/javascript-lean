import FlowClassPropertyFile
import Test262AsyncElements

/-! Common laws for running a partial class operation in a particular
    heap. Failed lookups, unsupported dispatch and thrown completions
    cannot witness a normal continuation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

variable {A B : Type} {h t u : Store}

def At (code : ProgramStep A) (h : Store) (out : Option (A × Store)) : Prop :=
  ∀ {x t}, Runs machine code h x t ↔ out = some (x,t)

def Updates (code : ProgramStep Unit) (h : Store) (out : Option Store) : Prop :=
  ∀ {t}, Runs machine code h () t ↔ out = some t

def require (cond : Prop) [Decidable cond] (next : ProgramStep A) : ProgramStep A :=
  if cond then next else .blocked "failed check in async class"

variable {code : ProgramStep A} {out : Option (A × Store)}

theorem At.of_exact {op : Flow.Effect.Step Store A}
    (ok : Flow.Effect.Implements machine code op) : At code h (op h) :=
  fun {_ _} => ok

theorem At.blocked {msg : String} : At (.blocked msg : ProgramStep A) h none := by
  intro a t
  constructor <;> intro bad <;> cases bad

theorem At.done {x : A} : At (.done x) h (some (x,h)) := by
  intro a t
  rw [Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

theorem At.read {k : Store → ProgramStep A} (ok : At (k h) h out) :
    At (.read k) h out := by
  intro a t
  exact Runs.read_iff.trans ok

theorem At.write (ok : At code u out) : At (.write u code) h out := by
  intro a t
  exact Runs.write_iff.trans ok

theorem At.choose (input : Option B) {k : B → ProgramStep A} {op : B → Option (A × Store)}
    (ok : ∀ v, At (k v) h (op v)) :
    At (choose input k) h (input >>= op) := by
  cases input with
  | none => exact blocked
  | some v => exact ok v

theorem At.require (cond : Prop) [Decidable cond] (ok : At code h out) :
    At (require cond code) h (do guard cond; out) := by
  by_cases good : cond
  · rw [AsyncElementsComposition.require,guard,ite_eq_left good,ite_eq_left good]
    exact ok
  · rw [AsyncElementsComposition.require,guard,ite_eq_right good,ite_eq_right good]
    exact blocked

theorem At.chain {first : ProgramStep B} {result : Option (B × Store)}
    {k : B → ProgramStep A} {op : B × Store → Option (A × Store)}
    (initial : At first h result) (next : ∀ v s, At (k v) s (op (v,s))) :
    At (first.bind k) h (result >>= op) := by
  intro a t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,s,one,two⟩
    rw [initial.mp one]
    exact (next v s).mp two
  · cases seen : result with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨v,s⟩ := pair
      exact fun ok => ⟨v,s,initial.mpr seen,(next v s).mpr ok⟩

theorem At.normal {first : Operation B} {result : Option (Objects.Completion B × Store)}
    {k : B → ProgramStep A} {op : B → Store → Option (A × Store)}
    (initial : At first h result) (next : ∀ v s, At (k v) s (op v s)) :
    At (Flow.ObjectEffect.normal first k) h
      (do let (.normal v,s) ← result | none
          op v s) := by
  intro a t
  rw [Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨v,s,one,two⟩
    rw [initial.mp one]
    exact (next v s).mp two
  · cases seen : result with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨c,s⟩ := pair
      cases c with
      | normal v => exact fun ok => ⟨v,s,initial.mpr seen,(next v s).mpr ok⟩
      | _ => intro bad; cases bad

theorem Updates.next {first : ProgramStep Unit} {result : Option Store}
    {k : Unit → ProgramStep A} {op : Store → Option (A × Store)}
    (initial : Updates first h result) (next : ∀ s, At (k ()) s (op s)) :
    At (first.bind k) h (result >>= op) := by
  intro a t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,s,one,two⟩
    rw [initial.mp one]
    exact (next s).mp two
  · cases seen : result with
    | none => intro bad; cases bad
    | some s => exact fun ok => ⟨(),s,initial.mpr seen,(next s).mpr ok⟩

theorem following {o : Option A} {k : A → Option B} {v : A} {result : Option B}
    (head : o = some v) (tail : k v = result) : (o >>= k) = result := by
  rw [head]
  exact tail

end JsProof.Test262.AsyncElementsComposition
