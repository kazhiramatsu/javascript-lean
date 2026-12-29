import Test262TemporalBoundaryNext

/-!
A for-of over an array of object references. The array may contain
equal dates, repeated durations or equal references. No lookup by
value determines which element is used. Every iteration writes the
Script binding and runs its body before the next request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

structure Entry (α : Type) where
  raw : String × α
  id : ObjectId

def Entry.cell (x : Entry α) : V := .object x.id
def Entry.binding (x : Entry α) := (key x.raw.1,x.cell)

abbrev Action (α S : Type) :=
  Entry α → Env → World S → Calendars → Env → World S → Calendars → Prop

structure Continued (e : Env) (w : World S) (c : Calendars) (g : Env) (t : World S)
    (a : Calendars) : Prop where
  kept : Extension w c t a
  locals : g.locals = e.locals
  vars : Vars variables g

def Closed (body : Action α S) (all : List (Entry α)) (start : World S) (store : Calendars) :=
  ∀ x ∈ all, ∀ e w c, Vars variables e → Extension start store w c →
    ∃ g u a, body x e w c g u a ∧ Continued e w c g u a

inductive Turns (strict : Bool) (r : Host) (i : ObjectId) (name : Key) (body : Action α S) :
    Nat → List (Entry α) → Env → World S → Calendars → Env → World S → Calendars → Prop where
  | endOf (stop : Dense.Stop r i k w t) : Turns strict r i name body k [] e w c e t c
  | more (h : Dense.Yield r i k w x.cell t) (assign : Write strict e name x.cell f)
      (act : body x f t c g u a) (next : Turns strict r i name body (k+1) xs g u a last final b) :
      Turns strict r i name body k (x::xs) e w c last final b

def ForOf (strict : Bool) (r : Host) (i : ObjectId) (name : Key) (body : Action α S)
    (xs : List (Entry α)) (e : Env) (w : World S) (c : Calendars)
    (g : Env) (u : World S) (a : Calendars) :=
  ∃ t, Dense.Opened r w i t ∧ Turns strict r i name body 0 xs e t c g u a

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {α : Type} {start : World S} {store : Calendars} {xs all : List (Entry α)}
  {name : Key} {body : Action α S} {e : Env} {k : Nat}

theorem turns (strict : Bool) (member : name ∈ variables) (act : Closed body all start store)
    (table : Dense.Table r w i (all.map Entry.cell)) (vars : Vars variables e)
    (before : Extension start store w c) (here : (all.map Entry.cell).drop k = xs.map Entry.cell)
    (within : ∀ x ∈ xs, x ∈ all) :
    ∃ g u a, Turns strict r i name body k xs e w c g u a ∧ Continued e w c g u a := by
  induction xs generalizing k w c e with
  | nil =>
    have endOf := Dense.stop table here
    exact ⟨_,_,_,.endOf endOf,same endOf.kept c,rfl,vars⟩
  | cons x xs ih =>
    rw [List.map_cons] at here
    have pull := Dense.pull table here
    have reply := same pull.kept c
    obtain ⟨f,assign,bound⟩ := TemporalChain.write strict x.cell vars member
    obtain ⟨mid,u,a,ran,after⟩ := act x (within x (.head _)) f _ _ bound (before.trans reply)
    have ex := reply.trans after.kept
    obtain ⟨g,z,b,next,done⟩ := ih (table.keep ex.kept) after.vars (before.trans ex)
      (Dense.position here).2.2 (fun y h => within y (.tail _ h))
    exact ⟨g,z,b,.more pull assign ran next,ex.trans done.kept,
      done.locals.trans (after.locals.trans assign.locals),done.vars⟩

theorem forOf (strict : Bool) (member : name ∈ variables) (act : Closed body all w c)
    (array : Dense.Table r w i (all.map Entry.cell)) (methods : Dense.Methods r w)
    (vars : Vars variables e) :
    ∃ g u a, ForOf strict r i name body all e w c g u a ∧ Continued e w c g u a := by
  obtain ⟨t,h⟩ := Dense.opened methods array
  have ex := same h.kept c
  obtain ⟨g,u,a,steps,done⟩ := turns strict member act (array.keep h.kept) vars ex
    (xs := all) List.drop_zero (fun _ h => h)
  exact ⟨g,u,a,⟨t,h,steps⟩,ex.trans done.kept,done.locals,done.vars⟩

end JsProof.Test262.TemporalBoundary
