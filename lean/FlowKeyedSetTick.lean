import FlowKeyedMethods
import FlowLinearOptional
import ObjectKeyedCombineInvariant

/-!
Compositional transitions for all seven Set operations. A client
supplies the live table projection and four independent programs.
Keys captures the before and after tables separately. Pull checks
the state after next and calls close only on an early break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedSet
open Values Objects Flow.Linear
open Keyed (Table Size)
open Keyed.Combine (Hooks Answer Point choose seed scanTable asked breaks pulled finish)
open KeyedGate (Trace)
variable {S : Type} {s t : S} {p q : Point} {op : Keyed.Op} {o : Hooks S} {a : Answer}


structure Actions (S : Type) where
  data : S → Table
  has : Objects.Value → Code S Bool
  keys : Code S Unit
  next : Code S (Option Objects.Value)
  close : Code S Unit

structure Models (m : Actions S) (o : Hooks S) : Prop where
  data : ∀ s, m.data s = o.data s
  has : ∀ k s, effect (m.has k) s = o.has s k
  keys : ∀ s, store m.keys s = o.keys s
  next : ∀ s, effect m.next s = o.next s
  close : ∀ s, store m.close s = o.close s

variable {m : Actions S}

def begin (m : Actions S) (op : Keyed.Op) (size : Size) : Code S Point :=
  .read fun s =>
    match choose op (Keyed.size (m.data s)) size with
    | .reject => .done (.done (.truth false))
    | .asks => .done (.ask 0 (seed op (m.data s) (m.data s)))
    | .iterates => m.keys.bind fun _ => .read fun t =>
        .done (.pull (seed op (m.data s) (m.data t)))

def query (m : Actions S) (op : Keyed.Op) (pos : Nat) (acc : Table) : Code S Point :=
  .read fun s =>
    match Keyed.advance (scanTable op (m.data s) acc) (.openAt pos) with
    | .done => .done (finish op acc)
    | .yield e j => (m.has e.key).bind fun found => .done (asked op j acc e.key found)

def consume (m : Actions S) (op : Keyed.Op) (acc : Table) : Code S Point :=
  m.next.bind fun
    | none => .done (finish op acc)
    | some k => .read fun t =>
      if breaks op k (m.data t) then m.close.bind fun _ => .done (.done (.truth false))
      else .done (.pull (pulled op k (m.data t) acc))

def tick (m : Actions S) (op : Keyed.Op) : Point → Code S Point
  | .start size => begin m op size
  | .ask pos acc => query m op pos acc
  | .pull acc => consume m op acc
  | .done _ => .blocked "already finished"

theorem tick_eq (valid : Models m o) (op : Keyed.Op) (p : Point) (s : S) :
    effect (tick m op p) s = Keyed.Combine.tick o op s p := by
  cases p with
  | done => rfl
  | start size =>
    rw [tick,begin,effect,valid.data,Keyed.Combine.tick]
    cases choose op (Keyed.size (o.data s)) size with
    | iterates =>
      dsimp only
      rw [resume,valid.keys]
      apply continue_eq
      intro t;rw [effect,valid.data];rfl
    | _ => rfl
  | ask pos acc =>
    rw [tick,query,effect,valid.data,Keyed.Combine.tick]
    cases Keyed.advance (scanTable op (o.data s) acc) (.openAt pos) with
    | done => rfl
    | yield entry j =>
      dsimp only
      rw [Flow.Linear.sequence,valid.has];rfl
  | pull acc =>
    rw [tick,consume,Flow.Linear.sequence,valid.next,Keyed.Combine.tick]
    apply continue_eq
    rintro ⟨v,t⟩
    cases v with
    | none => rfl
    | some k =>
      dsimp only
      rw [effect,valid.data]
      split
      · rw [resume,valid.close];rfl
      · rfl

theorem tick_iff (valid : Models m o) :
    Trace (tick m op p) s q t ↔ Keyed.Combine.Step o op s t q p := by
  rw [Trace,trace_iff,tick_eq valid,Keyed.Combine.tick_iff]

theorem close_reached {key : Objects.Value} {u : S} {acc : Table}
    (found : Trace m.next s (some key) u) (stop : breaks op key (m.data u) = true) :
    Trace (tick m op (.pull acc)) s (.done (.truth false)) t ↔ Trace m.close u () t := by
  rw [Trace,trace_iff,tick,consume,Flow.Linear.sequence,trace_iff.mp found]
  dsimp only [Option.bind,Bind.bind]
  rw [effect,ite_eq_left stop,resume,Trace,store_trace]
  cases store m.close u with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩
  | some z => constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.KeyedSet
