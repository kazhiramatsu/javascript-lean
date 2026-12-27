import Test262ClassPrivateOrderRead

/-!
A private assignment reference stores the receiver, the declaring
constructor and the label, with no early presence test. The check runs
against the heap returned by the intervening source operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)

abbrev Extract := World → Option (Outcome Memory V)

def initial : World :=
  ⟨[Classes.errorConstructor 1,Classes.errorPrototype 0],{}⟩

def refError (h : World) : Outcome Memory Address :=
  let (id,t) := h.allocate (Classes.errorInstance 1 [])
  (.throwValue (.object id),t)

def resolve (target : Option Address) (h : World) : Outcome Memory Address :=
  match target with
  | none => refError h
  | some a => (.normal a,h)

def write (h : World) (a : Address) (v : V) : Option (Outcome Memory Unit) :=
  match Classes.findSlot h a with
  | none => some (.typeError,h)
  | some (.field _) => CompoundPrivate.write (.data .undef) h a v
  | _ => none

def target (address : Option Address) (get : Extract) : Actions Memory Address where
  resolve h := some (resolve address h)
  rhs h _ := get h
  write := write

def assign (address : Option Address) (get : Extract) (h : World) :=
  Objects.Assignment.run (target address get) h

def Assigned (address : Option Address) (get : Extract) (h : World) (out : Outcome Memory V) :=
  Executes (target address get) h out

variable {address : Option Address} {extract : Extract} {h u : World}
  {out : Outcome Memory V} {a : Address} {e v : V} {d old : Datum}

theorem assign_iff : assign address extract h = some out ↔ Assigned address extract h out :=
  Objects.Assignment.run_iff

theorem uninitialized (h : World) (extract : Extract) :
    assign none extract h = some (.throwValue (.object h.nodes.length),
      (h.allocate (Classes.errorInstance 1 [])).2) :=
  assign_iff.mpr (.thrown rfl)

theorem uninitialized_fresh (h : World) :
    let err := h.nodes.length
    let t := (h.allocate (Classes.errorInstance 1 [])).2
    h.node err = none ∧ t.node err = some (Classes.errorInstance 1 []) :=
  ⟨h.allocate_fresh (Classes.errorInstance 1 []),h.node_allocate _⟩

theorem getter_error (failed : extract h = some (.throwValue e,u)) (a : Address) :
    assign (some a) extract h = some (.throwValue e,u) :=
  assign_iff.mpr (.normal rfl (.thrown failed))

theorem missing (absent : Classes.findSlot h a = none) (v : V) :
    write h a v = some (.typeError,h) := by
  rw [write,absent]

theorem missing_after (ran : extract h = some (.normal v,u))
    (absent : Classes.findSlot u a = none) :
    assign (some a) extract h = some (.typeError,u) :=
  assign_iff.mpr (.normal rfl (.normal ran (.failed (missing absent v))))

theorem stamped (ran : extract h = some (.normal (.primitive d),u))
    (added : Classes.findSlot u a = some (.field old)) :
    let t := Classes.putSlot u a (.field d)
    assign (some a) extract h = some (.normal (.primitive d),t) ∧
      CompoundPrivate.read t a = some (.normal (.primitive d),t) ∧
      ∀ b, b ≠ a → Classes.findSlot t b = Classes.findSlot u b := by
  have update := CompoundPrivate.data_written (m := .data .undef) (d := d) added
  have put : write u a (.primitive d) = some (.normal (),Classes.putSlot u a (.field d)) := by
    rw [write,added]
    exact update.1
  exact ⟨assign_iff.mpr (.normal rfl (.normal ran (.normal put rfl))),
    CompoundPrivate.read_data update.2,fun _ ne => Classes.find_other _ ne _⟩

theorem newly_present (ran : extract h = some (.normal (.primitive d),u))
    (before : Classes.findSlot h a = none) (after : Classes.findSlot u a = some (.field old)) :
    write h a (.primitive d) = some (.typeError,h) ∧
    assign (some a) extract h = some (.normal (.primitive d),Classes.putSlot u a (.field d)) :=
  ⟨missing before _,(stamped ran after).1⟩
end JsProof.Test262.ClassPrivateOrder
