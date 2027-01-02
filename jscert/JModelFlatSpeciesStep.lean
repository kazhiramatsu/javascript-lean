import JModelArraySource
import Test262ArrayFlatSpecies

/-!
Install each constructor before calling flatMap. The observer gets the
actual completion (including a thrown value) and the outgoing memory.
The initial array allocation, primitive conversion and counter writes
have distinct state transitions.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.FlatSpecies
open Test262 ArraySegment
open Test262.ArrayFlatSpecies
open Test262.ArrayFlat (Term Reply Reads)
open IteratorCells (Memory)
open IteratorCells.Id (global)
open IteratorMutate (setValue assigned)
open GeneratorMeta (num key)
variable {h t z : Memory}

def start (items : Term) (next : Nat → Part Memory) :=
  deliver (fun u => input u items) (fun u i v => input u items = some (i,v)) (fun ok => ok) next

def counter (fresh : Bool) (name : String) (n : Nat) : Part Memory :=
  update (fun u => ArrayFlat.writeVar u fresh name (num n))
    (fun u => ArrayFlat.IsWrite u fresh name (num n)) (fun ok => ArrayFlat.written ok)

def allocate (o : Objects.Object) (next : Nat → Part Memory) : Part Memory :=
  deliver (fun h => some (h.allocate o)) (fun h i t => h.allocate o = (i,t))
    (fun ok => Option.some.inj ok) next

def route (i : Nat) (v : Objects.Value) (r : Route)
    (check : Reply → Option Memory) (ok : Reply → Memory → Prop)
    (accept : ∀ {out t}, check out = some t → ok out t) : Part Memory :=
  thenNext (update (fun h => setValue h i Objects.ArraySpecies.ctorKey v)
    (fun h t => Objects.Set IteratorCells.invoke h i Objects.ArraySpecies.ctorKey v
      (.object i) h.nodes.length (.normal true,t)) (fun hit => assigned hit))
    (deliver (fun t => r.run t i) (fun t c u => r.Ran t i (c,u)) (fun hit => ran hit)
      fun c => update (fun u => check (c,u)) (fun u => ok (c,u)) (fun hit => accept hit))

theorem route_iff {i v r check ok accept} :
    (route i v r check ok accept).seen h z ↔
      ∃ t out, Objects.Set IteratorCells.invoke h i Objects.ArraySpecies.ctorKey v
        (.object i) h.nodes.length (.normal true,t) ∧ r.Ran t i out ∧ ok out z := by
  constructor
  · rintro ⟨u,w,c,t,run,test⟩; exact ⟨u,(c,t),w,run,test⟩
  · rintro ⟨u,⟨c,t⟩,w,run,test⟩; exact ⟨u,w,c,t,run,test⟩

def visit (i : Nat) (v : Objects.Value) (r : Route) (expected : Expected) :=
  route i v r (fun out => expected.check i out) (fun out => expected.Holds i out)
    (fun hit => correct hit)

theorem visit_iff {i v r e} : (visit i v r e).seen h z ↔ Cycle h i v r e z :=
  route_iff

def probe (x : Term) (e : Expected) : Part Memory :=
  start (.array .nil) fun i =>
    deliver (x.one false) (fun h v t => x.one false h = some (v,t)) (fun ok => ok)
      fun v => visit i v (direct false) e

theorem probe_iff {x e} : (probe x e).seen h z ↔ Reset h x e z := by
  constructor
  · rintro ⟨i,t,hit,v,u,read,rest⟩
    exact ⟨i,t,v,u,hit,read,visit_iff.mp rest⟩
  · rintro ⟨i,t,v,u,hit,read,rest⟩
    exact ⟨i,t,hit,v,u,read,visit_iff.mpr rest⟩

def probes (last want : Term) : List Term → Part Memory
  | [] => probe last (.array want)
  | x::xs => thenNext (probe x (.fails false)) (probes last want xs)

theorem probes_seen {xs last want} :
    (probes last want xs).seen h z ↔ Resets last want h xs z := by
  induction xs generalizing h with
  | nil =>
    constructor
    · exact fun p => .done (probe_iff.mp p)
    · intro p; cases p with | done x => exact probe_iff.mpr x
  | cons x xs ih =>
    constructor
    · rintro ⟨u,first,later⟩; exact .next (probe_iff.mp first) (ih.mp later)
    · intro p; cases p with | next a b => exact ⟨_,probe_iff.mpr a,ih.mpr b⟩

theorem probes_run {xs last want} :
    (probes last want xs).run h = resets h last want xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    change (reset h x (.fails false) >>= (probes last want xs).run) = _
    rw [resets]
    cases reset h x (.fails false) with
    | none => rfl
    | some _ => exact ih

def accessor (first : Bool) (i : Nat) (g : Getter) : Part Memory :=
  thenNext (counter first "called" g.start) <| allocate holder fun owner =>
  thenNext (visit i (.object owner) g.route g.expect) <|
  gate (fun u => ArrayThis.checkedField u global (key "called") (num g.count))
    (fun u => Reads u global (key "called") (num g.count)) (fun ok => ArrayThis.checked_get ok)
    skip

theorem accessor_iff {first i g} :
    (accessor first i g).seen h z ↔ Getter.Done first i h g z := by
  constructor
  · rintro ⟨t,write,owner,u,fresh,_,call,count,rfl⟩
    have absent := t.allocate_fresh holder
    rw [fresh] at absent
    exact ⟨t,owner,u,write,fresh,absent,visit_iff.mp call,count⟩
  · rintro ⟨t,owner,u,write,fresh,_,call,count⟩
    exact ⟨t,write,owner,u,fresh,z,visit_iff.mpr call,count,rfl⟩

def chain (i : Nat) : List Getter → Bool → Part Memory
  | [],_ => skip
  | g::gs,first => thenNext (accessor first i g) (chain i gs false)

theorem chain_iff {i first gs} :
    (chain i gs first).seen h z ↔ Sequence i first h gs z := by
  induction gs generalizing h first with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro p; cases p; rfl
  | cons g gs ih =>
    constructor
    · rintro ⟨t,head,tail⟩; exact .cons (accessor_iff.mp head) (ih.mp tail)
    · intro p; cases p with | cons a b => exact ⟨_,accessor_iff.mpr a,ih.mpr b⟩

theorem chain_run {i first gs} :
    (chain i gs first).run h = sequence first i h gs := by
  induction gs generalizing h first with
  | nil => rfl
  | cons g gs ih =>
    change (g.run first i h >>= (chain i gs false).run) = _
    rw [sequence]
    cases g.run first i h with
    | none => rfl
    | some _ => exact ih

end JsProof.JSCert.Registered.FlatSpecies
