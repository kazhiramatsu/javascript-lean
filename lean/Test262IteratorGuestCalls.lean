import Test262IteratorGuestMatrix

/-! A callback runs in its own lexical realm even when a borrowed
method supplied the helper. In particular, a singleton array created
by the flat mapper inherits the callback realm's array iterator. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuest
open Objects
open GeneratorMeta (V key)
open IteratorTrace (Memory Cell Response stuck callback)
open IteratorRealms (Side)
open IteratorForeign (Read access via callId read)
open Assignment.Closing (Hooks)

def arrow (h : Memory) (v : V) : Param → Response
  | .identity => callback h v (.plain .identity)
  | .truth => callback h v (.plain (.constant (.flag true)))
  | .wrap => callback h v (.plain .wrap)
  | _ => stuck h

def invoke (p : Param) (h : Memory) : V → List V → Response
  | .primitive .undef,[v,_] => arrow h v p
  | _,_ => stuck h

def hooks (base : Hooks Cell) (b : Bound) : Hooks Cell :=
  ⟨fun fn self args h => if b.arg = .object fn then invoke b.row.param h self args
    else base.call fn self args h,
   fun h fn => decide (b.arg = .object fn) || base.callable h fn⟩

theorem local_callback (base : Hooks Cell) {b : Bound} {fn : ObjectId}
    (bound : b.arg = .object fn) (h : Memory) (v ix : V) :
    (hooks base b).call fn .undef [v,ix] h = arrow h v b.row.param := by
  dsimp only [hooks]
  rw [ite_eq_left bound]
  rfl

theorem forwarding (base : Hooks Cell) {b : Bound} {fn : ObjectId}
    (other : b.arg ≠ .object fn) (h : Memory) (self : V) (args : List V) :
    (hooks base b).call fn self args h = base.call fn self args h := by
  dsimp only [hooks]
  rw [ite_eq_right other]

def context (ops : Hooks Cell) : Iteration.Guard.Context Cell :=
  {IteratorStream.context IteratorShape.ordinary with hooks := ops}

def arrays := IteratorStream.ops IteratorShape.ordinary

inductive Path where
  | direct | borrowed

def method (h : Memory) (r : Side) (m : IteratorPlan.Method) (i : ObjectId) : Path → Bool
  | .direct => access h i (key m.label) (.object (r.method m))
  | .borrowed =>
    access h r.prototype (key m.label) (.object (r.method m)) && via h r (r.method m)

def MethodRead (h : Memory) (r : Side) (m : IteratorPlan.Method) (i : ObjectId) : Path → Prop
  | .direct => Read h i (key m.label) (.object (r.method m))
  | .borrowed => Read h r.prototype (key m.label) (.object (r.method m)) ∧
    Read h (r.method m) (key "call") (.object (callId r))

theorem method_read {h r m i path} (ok : method h r m i path = true) : MethodRead h r m i path := by
  cases path with
  | direct => exact read ok
  | borrowed =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨read a,read b⟩

theorem inherited (m : IteratorPlan.Method) (r : Side) :
    via IteratorForeign.home r (r.method m) = true := by
  cases m <;> cases r <;> rfl

end JsProof.Test262.IteratorGuest
