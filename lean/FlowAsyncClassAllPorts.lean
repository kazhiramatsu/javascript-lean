import FlowAsyncClassAllCall
import FlowJobQueue

/-! Class execution operates on the heap of a batch. The batch in turn
    inhabits the active part of the shared reaction machine. Both lenses
    preserve the rest of their enclosing state on every write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open Classes.ClassFlow

abbrev BCode := Flow.Plan Batch Dispatch Reply
abbrev Turn := Async.Job Work
abbrev Request := Sum Dispatch Unit
abbrev Response := Sum Reply (List Turn)
abbrev Code := Flow.Plan Machine Request Response
abbrev System := Flow.System Machine Request Response

def classes : Flow.Component Store Dispatch Reply Batch Dispatch Reply where
  view b := b.heap
  put b h := {b with heap := h}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := id
  pack := id
  unpack := some
  roundtrip _ := rfl

abbrev batchVM := Flow.plain (fun q => classes.lift id (ClassFlow.expand q))

theorem class_fits : classes.Fits machine batchVM :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

def active : Flow.Component Batch Dispatch Reply Machine Request Response where
  view s := s.active
  put s b := {s with active := b}
  read_put _ _ := rfl
  put_read _ := rfl
  last _ _ _ := rfl
  send := .inl
  pack := .inl
  unpack | .inl r => some r | _ => none
  roundtrip _ := rfl

variable {S Q R A : Type} {m : Flow.System S Q R}
  {s u : S} {code : Flow.Plan S Q R Unit} {out : Option S}

def Goes (m : Flow.System S Q R) (code : Flow.Plan S Q R Unit) (s : S) (out : Option S) :=
  ∀ {t}, Runs m code s () t ↔ out = some t

def demand (o : Option A) (k : A → Flow.Plan S Q R Unit) : Flow.Plan S Q R Unit :=
  match o with
  | none => .blocked "missing reaction input"
  | some x => k x

def check (ok : Prop) [Decidable ok] (next : Flow.Plan S Q R Unit) : Flow.Plan S Q R Unit :=
  if ok then next else .blocked "failed prerequisite"

theorem Goes.blocked {msg : String} : Goes m (.blocked msg) s none := by
  intro t
  constructor <;> intro bad <;> cases bad

theorem Goes.read {k : S → Flow.Plan S Q R Unit} (h : Goes m (k s) s out) :
    Goes m (.read k) s out := fun {_} => Runs.read_iff.trans h

theorem Goes.write (h : Goes m code u out) : Goes m (.write u code) s out :=
  fun {_} => Runs.write_iff.trans h

theorem Goes.done : Goes m (.done ()) s (some s) := by
  intro t
  rw [Runs.done_iff,and_iff_right rfl,Option.some.injEq]

theorem Goes.stop : Goes m (.write u (.done ())) s (some u) := write done

theorem Goes.demand (o : Option A) {k : A → Flow.Plan S Q R Unit} {f : A → Option S}
    (ok : ∀ x, Goes m (k x) s (f x)) : Goes m (demand o k) s (o >>= f) := by
  cases o with
  | none => exact blocked
  | some x => exact ok x

theorem Goes.check (ok : Prop) [Decidable ok] (h : Goes m code s out) :
    Goes m (check ok code) s (do guard ok; out) := by
  by_cases good : ok
  · rw [AsyncClassAllComposition.check,guard,ite_eq_left good,ite_eq_left good]
    exact h
  · rw [AsyncClassAllComposition.check,guard,ite_eq_right good,ite_eq_right good]
    exact blocked

theorem Goes.chain {next : Flow.Plan S Q R Unit} {op : S → Option S}
    (h : Goes m code s out) (later : ∀ w, Goes m next w (op w)) :
    Goes m (code.bind fun _ => next) s (out >>= op) := by
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,one,two⟩
    rw [h.mp one]
    exact (later u).mp two
  · cases first : out with
    | none => intro bad; cases bad
    | some u => exact fun ok => ⟨(),u,h.mpr first,(later u).mpr ok⟩

variable {a b : Batch} {x : BCode Unit}

abbrev Updates := Goes batchVM

def record (op : Ledger → Option Ledger) (next : BCode Unit) : BCode Unit :=
  .read fun w => demand (op w.ledger) fun p => .write (w.store p) next

def allocate (next : BCode Unit) : BCode Unit :=
  .read fun w => .write (w.store w.ledger.alloc) next

theorem Goes.record (op : Ledger → Option Ledger) {rest : Ledger → Option Batch}
    (ok : ∀ p, Updates x (b.store p) (rest p)) :
    Updates (record op x) b (op b.ledger >>= rest) := by
  apply Goes.read
  apply Goes.demand
  exact fun p => Goes.write (ok p)

theorem Goes.allocate {result : Option Batch}
    (ok : Updates x (b.store b.ledger.alloc) result) : Updates (allocate x) b result :=
  Goes.read (Goes.write ok)

theorem Goes.classCall {c : ProgramStep A} {next : A → BCode Unit}
    {op : Option (A × Store)} {f : A × Store → Option Batch}
    (run : AsyncElementsComposition.At c b.heap op)
    (after : ∀ v h, Updates (next v) {b with heap := h} (f (v,h))) :
    Updates ((classes.lift id c).bind next) b (op >>= f) := by
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,s,call,rest⟩
    obtain ⟨a,h,first,rfl,rfl⟩ := (class_fits.iff id).mp call
    rw [run.mp first]
    exact (after a h).mp rest
  · cases got : op with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨a,h⟩ := pair
      exact fun ok => ⟨a,_,class_fits.forward id (run.mpr got) rfl,(after a h).mpr ok⟩

theorem nested {B C : Type} (o : Option A) (f : A → Option B) (g : B → Option C) :
    ((o >>= f) >>= g) = (o >>= fun v => f v >>= g) := by
  cases o <;> rfl

end JsProof.Test262.AsyncClassAllComposition
