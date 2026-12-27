import Test262NumberFormatScript

/-!
Resolve direct methods with a primitive or object receiver. Borrowed
methods resolve the function and its inherited call before evaluating
an explicit receiver. Argument expressions run before ThisNumberValue,
while conversion hooks are deferred until after that check.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

def base : V → Option ObjectId
  | .object i => some i
  | .primitive (.number _) => some Brand.number.prototype
  | _ => none

def member (h : World) (method : Method) (self : V) : Option Unit := do
  let id ← base self
  direct h method id

def Member (h : World) (method : Method) (self : V) :=
  ∃ i, base self = some i ∧ ClassBoxed.Data h i (key method.label) (.object method.id) ∧
    Get plain.calls h i (key method.label) self h.nodes.length (.normal (.object method.id),h)

def methodOption (h : World) (m : Method) (detached : Bool) :=
  if detached then alias h m else direct h m Brand.number.prototype

def borrow (h : World) (m : Method) (detached : Bool) : Option Unit := do
  methodOption h m detached
  checkCall h m

def Borrowed (h : World) (m : Method) (detached : Bool) :=
  (if detached then ObjectBox.lookup h m.label = some (.object m.id)
   else ClassBoxed.Data h Brand.number.prototype (key m.label) (.object m.id)) ∧
  ClassBoxed.Data h m.id (key "call") (.object callId)

def resolve (h : World) (req : Request) : Option (V × World) :=
  match req.route with
  | .direct => do
    let (self,t) ← eval h req.self
    member t req.method self
    return (self,t)
  | .through => do
    borrow h req.method false
    eval h req.self
  | .detached => do
    borrow h req.method true
    eval h req.self

def Resolved (h : World) (req : Request) (self : V) (t : World) :=
  match req.route with
  | .direct => Evaluated h self t req.self ∧ Member t req.method self
  | .through => Borrowed h req.method false ∧ Evaluated h self t req.self
  | .detached => Borrowed h req.method true ∧ Evaluated h self t req.self

def perform (h : World) (req : Request) : Option (Reply × World) := do
  let (self,t) ← resolve h req
  let (arg,u) ← eval t req.arg
  call u req.method self arg

def Performed (h : World) (req : Request) (out : Reply) (z : World) :=
  ∃ self t arg u, Resolved h req self t ∧ Evaluated t arg u req.arg ∧
    Called u req.method self arg out z

variable {h t z : World} {i : ObjectId} {m : Method} {self v : V} {k : Key}
  {detached : Bool} {req : Request} {out : Reply}

theorem same_data (seen : ObjectBox.read h i k = some v) (self : V) :
    Get plain.calls h i k self h.nodes.length (.normal v,h) := by
  obtain ⟨hit,found,done⟩ := unpack seen
  cases hit with
  | none => cases done;exact ⟨_,search_iff.mpr found,.absent⟩
  | some r =>
    obtain ⟨_,d⟩ := r
    cases d <;> cases done
    exact ⟨_,search_iff.mpr found,.data⟩

theorem member_iff : member h m self = some () ↔ Member h m self := by
  constructor
  · intro ok
    obtain ⟨_,inner,got⟩ := unpack ok
    have found := direct_iff.mp got
    exact ⟨_,inner,found,same_data found.1 self⟩
  · rintro ⟨_,inner,found,_⟩
    exact repack inner (direct_iff.mpr found)

theorem borrow_iff : borrow h m detached = some () ↔ Borrowed h m detached := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,found,called⟩ := unpack ok
    refine ⟨?_,call_iff.mp called⟩
    cases detached with
    | true => exact alias_iff.mp found
    | false => exact direct_iff.mp found
  · rintro ⟨found,called⟩
    refine repack (x := ()) ?_ (call_iff.mpr called)
    cases detached with
    | true => exact alias_iff.mpr found
    | false => exact direct_iff.mpr found

theorem resolve_iff : resolve h req = some (self,t) ↔ Resolved h req self t := by
  cases req with
  | mk method route arg input =>
    cases route with
    | direct =>
      constructor
      · intro ok
        obtain ⟨⟨_,_⟩,run,ok⟩ := unpack ok
        obtain ⟨⟨⟩,got,done⟩ := unpack ok
        cases done
        exact ⟨eval_iff.mp run,member_iff.mp got⟩
      · rintro ⟨run,got⟩
        exact repack (eval_iff.mpr run) (repack (member_iff.mpr got) rfl)
    | through | detached =>
      constructor
      · intro ok
        obtain ⟨⟨⟩,seen,done⟩ := unpack ok
        exact ⟨borrow_iff.mp seen,eval_iff.mp done⟩
      · rintro ⟨seen,done⟩
        exact repack (borrow_iff.mpr seen) (eval_iff.mpr done)

theorem perform_iff : perform h req = some (out,z) ↔ Performed h req out z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,resolved,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,arg,done⟩ := unpack ok
    exact ⟨_,_,_,_,resolve_iff.mp resolved,eval_iff.mp arg,called_iff.mp done⟩
  · rintro ⟨_,_,_,_,resolved,arg,done⟩
    exact repack (resolve_iff.mpr resolved) (repack (eval_iff.mpr arg) (called_iff.mpr done))
end JsProof.Test262.NumberFormat
