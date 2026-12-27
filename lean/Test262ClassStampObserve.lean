import Test262ClassStampConstruct

/-!
Each successful throw assertion has a specific abrupt completion. A
failing initializer retains its earlier effects, including effects on
the captured cell. A callback-local class binding does not escape.
The comparison for the proxy log observes every key in order.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Stamp
open Values Objects

def World.bindObj (w : World) (name : String) (id : ObjectId) : World :=
  let h := w.heap
  {w with heap := {h with extra := {h.extra with locals := (name,id)::h.extra.locals}}}

def World.maybeBind (w : World) (name : Option String) (id : ObjectId) : World :=
  match name with
  | none => w
  | some name => w.bindObj name id

def World.emptyObject (w : World) (name : String) : World :=
  let (id,h) := w.heap.allocate {}
  ({w with heap := h} : World).bindObj name id

def World.wrap (w : World) (name target : String) : Option World := do
  let id ← bound w.heap target
  guard (lookup id w.routes).isNone
  let (proxy,next) := createProxy w id false
  return next.bindObj name proxy

def World.save (w : World) (name : String) (d : Datum) : World :=
  {w with saved := (name,d)::w.saved}

def World.assign (w : World) (target key : String) (value : Datum) : Option World := do
  let id ← lookup target w.heap.extra.locals
  let k ← nameKey key
  if (lookup id w.routes).isSome then none
  else
    let (.normal true,h) ←
      Objects.set noCalls w.heap id k (.primitive value) (.object id) w.heap.nodes.length | none
    return {w with heap := h}

def Assigned (w : World) (target key : String) (value : Datum) (next : World) : Prop :=
  ∃ id k h, lookup target w.heap.extra.locals = some id ∧ nameKey key = some k ∧
    lookup id w.routes = none ∧
    Objects.Set noCalls w.heap id k (.primitive value) (.object id) w.heap.nodes.length
      (.normal true,h) ∧ next = {w with heap := h}

theorem assigned {w : World} {target key value next}
    (ok : w.assign target key value = some next) : Assigned w target key value next := by
  rw [World.assign] at ok
  obtain ⟨id,localRef,ok⟩ := splitBind ok
  obtain ⟨k,named,ok⟩ := splitBind ok
  cases ordinary : lookup id w.routes with
  | some _ => rw [ordinary] at ok; cases ok
  | none =>
    rw [ordinary] at ok
    obtain ⟨⟨out,h⟩,written,ok⟩ := splitBind ok
    cases out with
    | normal flag =>
      cases flag with
      | false => cases ok
      | true =>
        cases ok
        exact ⟨id,k,h,localRef,named,ordinary,set_iff.mpr written,rfl⟩
    | _ => cases ok

def Expr.read (setup : Setup) (w : World) : Expr → Option (Datum × World)
  | .localRef name => do
    if setup.cell == some name then return (w.heap.extra.cell,w)
    return (← lookup name w.saved,w)
  | .field target key => do
    let id ← bound w.heap target
    guard (lookup id w.routes).isNone
    return (← readData w.heap id key,w)
  | .call q => do
    let (.normal d,next) ← q.invoke w | none
    return (d,next)

def World.leave (w : World) (h : Store) : World :=
  {w with heap := {h with extra := {h.extra with classes := w.heap.extra.classes}}}

def Test.run (defs : List Decl) (w : World) : Test → Option (Answer Unit)
  | .make q => do
    let (out,next) ← construct defs w q
    return (out.map (fun _ => ()),next)
  | .call q => do
    let (out,next) ← q.invoke w
    return (out.map (fun _ => ()),next)
  | .declare d tail => do
    let (out,h) ← introduce w.heap d.spec
    match out with
    | .normal () => if tail then none else return (.normal (),w.leave h)
    | .typeError => return (.typeError,w.leave h)
    | .throwValue e => return (.throwValue e,w.leave h)

inductive Tried (defs : List Decl) (w : World) : Test → Objects.Completion Unit → World → Prop
  | make : Constructed defs w q (result,next) →
      Tried defs w (.make q) (result.map (fun _ => ())) next
  | call : Call.invoke q w = some (result,next) →
      Tried defs w (.call q) (result.map (fun _ => ())) next
  | declare {d : Decl} : introduce w.heap d.spec = some (result,h) →
      (result = .normal () → tail = false) →
      Tried defs w (.declare d tail) result (w.leave h)

theorem tried {defs w t status next} (ok : Test.run defs w t = some (status,next)) :
    Tried defs w t status next := by
  cases t with
  | make q =>
    rw [Test.run] at ok
    obtain ⟨⟨out,after⟩,ran,ok⟩ := splitBind ok
    cases ok
    exact .make (constructed ran)
  | call q =>
    rw [Test.run] at ok
    obtain ⟨⟨out,after⟩,ran,ok⟩ := splitBind ok
    cases ok
    exact .call ran
  | declare d tail =>
    rw [Test.run] at ok
    obtain ⟨⟨out,h⟩,ran,ok⟩ := splitBind ok
    cases out with
    | normal u =>
      cases u
      cases tail with
      | true => cases ok
      | false => cases ok; exact .declare ran (fun _ => rfl)
    | typeError | throwValue _ =>
      cases ok
      exact .declare ran (by intro h; cases h)

def ErrorKind.accepts (e : ErrorKind) (w : World) (out : Objects.Completion Unit) : Bool :=
  match e,out with
  | .typeError,.typeError => true
  | .harness,c => isHarnessError w.heap c
  | _,_ => false

def ErrorKind.Caught (e : ErrorKind) (w : World) (out : Objects.Completion Unit) : Prop :=
  match e with
  | .typeError => out = .typeError
  | .harness => HarnessException w.heap out

theorem ErrorKind.accepts_iff (e : ErrorKind) (w : World) (out : Objects.Completion Unit) :
    e.accepts w out = true ↔ e.Caught w out := by
  cases e with
  | typeError =>
    cases out with
    | typeError => exact iff_of_true rfl rfl
    | _ => exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  | harness => exact recognized_iff _ _

theorem ErrorKind.Caught.abrupt {e w out} (ok : ErrorKind.Caught e w out) :
    out ≠ .normal () := by
  intro eq
  subst out
  cases e <;> cases (ErrorKind.accepts_iff _ _ _).mpr ok

theorem Tried.before_unreachable {defs w d status next kind}
    (attempt : Tried defs w (.declare d true) status next)
    (caught : ErrorKind.Caught kind next status) :
    ∃ h, introduce w.heap d.spec = some (status,h) ∧ status ≠ .normal () ∧
      next.heap.extra.cell = h.extra.cell := by
  cases attempt with
  | declare ran _ => exact ⟨_,ran,caught.abrupt,rfl⟩

def logMatches (w : World) (keys : List Text) : Bool :=
  Elements.sameArray (w.log.map Datum.text) (keys.map Datum.text)

theorem mapped_keys (xs ys : List Text) (ok : xs.map Datum.text = ys.map Datum.text) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => cases ok
  | cons x xs ih =>
    cases ys with
    | nil => cases ok
    | cons y ys =>
      obtain ⟨same,rest⟩ := List.cons.inj ok
      cases Datum.text.inj same
      exact congrArg (List.cons x) (ih ys rest)

theorem logMatches_iff (w : World) (keys : List Text) :
    logMatches w keys = true ↔ w.log = keys := by
  rw [logMatches,Elements.sameArray_iff]
  exact ⟨mapped_keys _ _,congrArg (List.map Datum.text)⟩
end JsProof.Test262.Classes.Stamp
