import ObjectSuperStore

/-!
Capture the superclass before ToPropertyKey. For a key conversion that
moves the home object's prototype, all reads and writes here are based
at the original parent in the changed heap. This covers a pure RHS,
binary compound assignment and both positions of an update.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.SuperRef
open Values

open Compound.Property (Hooks Expression)
variable {S : Type}

def literal (v : Value) : Expression S := fun h => some (.normal v,h)

structure Change where
  home : ObjectId
  original : ObjectId
  replacement : ObjectId
  name : Value
  key : Key

def Change.receiver (c : Change) := Value.object c.home
def Change.pending (c : Change) : Pending := ⟨.object c.original,c.name,c.receiver⟩
def Change.location (c : Change) : Location := ⟨.object c.original,c.key,c.receiver⟩

def Parent (h : Heap S) (home parent : ObjectId) :=
  ∃ obj, h.node home = some obj ∧ obj.prototype = some parent

structure Change.Captured (c : Change) (ops : Hooks S) (h t : Heap S) : Prop where
  before : Parent h c.home c.original
  key : Compound.Property.key ops h c.name = some (.normal c.key,t)
  after : Parent t c.home c.replacement
  different : c.original ≠ c.replacement

def Change.Gets (c : Change) (ops : Hooks S) (h : Heap S) (v : Value) (t : Heap S) :=
  Get ops.calls h c.original c.key c.receiver h.nodes.length (.normal v,t)

def Change.Sets (c : Change) (ops : Hooks S) (h : Heap S) (v : Value) (t : Heap S) :=
  Set ops.calls h c.original c.key v c.receiver h.nodes.length (.normal true,t)

variable {c : Change} {ops : Hooks S} {h t u w z : Heap S} {v old new rhs : Value}

theorem Change.Captured.fixed (step : c.Captured ops h t) :
    resolve c.home (literal c.receiver) (literal c.name) h = some (.normal c.pending,h) := by
  obtain ⟨obj,here,before⟩ := step.before
  exact resolved.mpr ⟨h,obj,rfl,rfl,here,by rw [before];rfl⟩

theorem Change.Captured.changed (step : c.Captured ops h t) :
    ¬ Parent t c.home c.original := by
  rintro ⟨obj,here,proto⟩
  obtain ⟨_,there,after⟩ := step.after
  cases Option.some.inj (here.symm.trans there)
  exact step.different (Option.some.inj (proto.symm.trans after))

theorem Change.Captured.read (step : c.Captured ops h t) (got : c.Gets ops t v u) :
    SuperRef.read ops h c.pending = some (.normal (c.location,v),u) :=
  normal_read.mpr ⟨c.original,h,c.key,t,rfl,step.key,got,rfl⟩

theorem Change.Captured.evaluated (step : c.Captured ops h t) (got : c.Gets ops t v u) :
    evaluate ops c.home (literal c.receiver) (literal c.name) h = some (.normal v,u) := by
  rw [evaluate,step.fixed]
  change Compound.chain (SuperRef.read ops h c.pending) _ = _
  rw [step.read got];rfl

theorem Change.Sets.written (put : c.Sets ops h v t) (strict : Bool) :
    write ops strict h c.location v = some (.normal (),t) :=
  write_iff.mpr (.normal (x := c.original) (t := h) rfl ⟨_,put,by cases strict <;> rfl⟩)

theorem Change.Captured.assigned (step : c.Captured ops h t) (put : c.Sets ops t v u)
    (strict : Bool) :
    Assignment.Executes
      (assignment ops strict c.home (literal c.receiver) (literal c.name) (literal v)) h
      (.normal v,u) := by
  refine Assignment.normal_iff.mpr ⟨c.pending,h,h,step.fixed,rfl,?_⟩
  exact (put_iff (ops := ops) (h := h) (strict := strict) (ref := c.pending) (v := v)).mpr
    (.normal (x := c.original) (t := h) rfl
      (.normal step.key ⟨_,put,by cases strict <;> rfl⟩))

theorem Change.Captured.binary (strict : Bool) (a : Compound.Arithmetic S)
    (op : Compound.Binary) (step : c.Captured ops h t) (got : c.Gets ops t old u)
    (eval : Compound.Calculated a op u old rhs (.normal new,w))
    (put : c.Sets ops w new z) :
    Compound.Executes (compound ops strict c.home (literal c.receiver) (literal c.name)
      (literal rhs) (fun q b => Compound.calculate a b q)) (.binary op) h (.normal new,z) :=
  Compound.binary_iff.mpr ⟨c.pending,h,c.location,old,u,rhs,u,w,step.fixed,step.read got,
    rfl,Compound.calculate_iff.mpr eval,put.written strict⟩

theorem Change.Captured.updated (strict : Bool) (a : Compound.Arithmetic S)
    (op : Update.Operation) (sum : Update.Sum) (step : c.Captured ops h t)
    (got : c.Gets ops t v u) (numeric : Compound.Converted a .sub u v (.normal old,w))
    (adj : Update.adjust sum op.dir old = some new) (put : c.Sets ops w new z) :
    Update.Executes (update ops strict c.home (literal c.receiver) (literal c.name) a sum)
      op h (.normal (op.returned old new),z) :=
  Update.normal_iff.mpr ⟨c.pending,h,c.location,v,u,old,w,new,step.fixed,step.read got,numeric,
    adj,put.written strict,rfl⟩

end JsProof.Objects.SuperRef
