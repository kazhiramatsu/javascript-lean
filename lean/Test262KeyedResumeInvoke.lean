import Test262KeyedResumeSlots

/-!
The closed path creates a fresh result without reading the old
collection. A suspended path checks the current table and runs the
same value/pair construction used for ordinary keyed iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedIterator (Iterator State View iterProto nextId method defaultView canonicalView)
open KeyedTable (Brand verifyRead verify_iff bound bound_iff)
open ObjectBox (World)
open Keyed (Cursor Scan)
open Generator (Phase Located Valid)

abbrev Answer := Objects.Completion V × State

def closed (s : State) : Answer :=
  let (v,u) := KeyedIterator.result s.data .undef true
  (.normal v,{s with data := u})

def update (s : State) (t : KeyedTable.State) (g : Located Iterator) (scan : Scan) : State :=
  State.store {s with data := t} g.address {g.context with cursor := scan.cursor}

def start (s : State) (g : Located Iterator) : Option Answer := do
  let table ← s.data.table g.context.owner
  guard (decide (table.kind = g.context.kind))
  let scan := Keyed.advance table.entries g.context.cursor
  let (v,t) ← KeyedIterator.pack s.data g.context scan
  return (.normal v,update s t g scan)

def handlers : Generator.Steps Brand Iterator State V :=
  ⟨slot,fun s _ => some (closed s),start⟩

def invoke (s : State) (b : Brand) (r : V) := Generator.resume handlers s b r

inductive Called (s : State) (b : Brand) (r : V) : Answer → Prop
  | denied : (¬ ∃ g, Valid (slot s) b r g) → Called s b r (.typeError,s)
  | done : Valid (slot s) b r g → g.context.cursor = .closed → Called s b r (closed s)
  | next : Valid (slot s) b r g → g.context.cursor ≠ .closed →
      s.data.table g.context.owner = some ⟨g.context.kind,xs⟩ →
      Keyed.Advanced xs g.context.cursor scan →
      KeyedIterator.Packed s.data g.context v t scan →
      Called s b r (.normal v,update s t g scan)

variable {s t : State} {i : ObjectId} {r v : V} {b : Brand} {g : Located Iterator}
  {out : Answer} {it : Iterator}

theorem closed_iff (valid : Valid (slot s) b r g) :
    g.phase = .completed ↔ g.context.cursor = .closed := by
  rw [(valid_iff.mp valid).2.2.2]
  cases g.context.cursor with
  | closed => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | openAt k => cases k <;> constructor <;> intro bad <;> cases bad

theorem invoke_iff : invoke s b r = some out ↔ Called s b r out := by
  rw [invoke,Generator.resume_iff]
  constructor
  · intro h
    cases h with
    | denied no => exact .denied no
    | closed ok ended report =>
      cases report
      exact .done ok ((closed_iff ok).mp ended)
    | @enter g _ ok live entry =>
      change start s g = some out at entry
      obtain ⟨⟨kind,xs⟩,table,rest⟩ := unpack entry
      obtain ⟨_,check,rest⟩ := unpack rest
      have eq : kind = g.context.kind := of_decide_eq_true (guarded check)
      subst kind
      obtain ⟨⟨_,_⟩,made,done⟩ := unpack rest
      cases done
      exact .next ok (fun closed => live ((closed_iff ok).mpr closed)) table
        (Keyed.advance_iff.mp rfl) (KeyedIterator.pack_iff.mp made)
  · intro h
    cases h with
    | denied no => exact .denied no
    | done valid h => exact .closed valid ((closed_iff valid).mpr h) rfl
    | @next g _ _ _ _ valid live found step packed =>
      refine .enter valid (fun e => live ((closed_iff valid).mp e)) ?_
      change start s g = _
      refine repack found (repack (x:=()) (by dsimp only;rw [decide_eq_true rfl];rfl) ?_)
      dsimp only
      rw [Keyed.advance_iff.mpr step]
      exact repack (KeyedIterator.pack_iff.mpr packed) rfl

theorem rejected : Called s b r (.typeError,t) ↔
    (¬ ∃ i it, r = .object i ∧ s.find i = some it ∧ it.kind = b) ∧ t = s := by
  constructor
  · intro called
    cases called with
    | denied no =>
      refine ⟨?_,rfl⟩
      rintro ⟨i,it,rfl,hit,rfl⟩
      exact no ⟨_,ready hit⟩
  · rintro ⟨no,rfl⟩
    apply Called.denied
    rintro ⟨g,ok⟩
    obtain ⟨receiver,whereAt,kind,_⟩ := valid_iff.mp ok
    exact no ⟨_,_,receiver,whereAt,kind⟩

theorem Called.unique (ran : Called s b r out) (other : Called s b r result) : out = result :=
  Option.some.inj ((invoke_iff.mpr ran).symm.trans (invoke_iff.mpr other))

theorem Called.tables (ran : Called s b r out) : out.2.data.tables = s.data.tables := by
  cases ran with
  | denied | done => rfl
  | next _ _ _ _ made => exact made.unchanged

theorem closed_result (s : State) :
    ∃ i, (closed s).1 = .normal (.object i) ∧ s.data.heap.node i = none ∧
      (closed s).2.data.heap.node i = some (KeyedIterator.resultObject .undef true) ∧
      (closed s).2.iterators = s.iterators :=
  ⟨_,rfl,Heap.allocate_fresh s.data.heap (KeyedIterator.resultObject .undef true),
    Heap.node_allocate s.data.heap (KeyedIterator.resultObject .undef true),rfl⟩

end JsProof.Test262.KeyedResume
