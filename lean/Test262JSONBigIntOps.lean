import Test262JSONBigIntCall

/-! Connect GetV, Call and unboxing to SerializeJSONProperty. A
single BigInt root reaches at most one hook getter. Reserve an
otherwise inaccessible fresh identity for its returned arrow. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONBigInt
open Objects
open Values (Text)
open GeneratorMeta (V)
open Objects.Assign (bind_some_iff)

structure Site where
  strict : Bool
  arrowId : ObjectId
  replacer : Option Replacer

def callable (site : Site) (s : State) (id : ObjectId) : Bool :=
  id == site.arrowId || (site.replacer.isSome && id == site.arrowId + 1) || (lookup s id).isSome

def invoke (site : Site) (s : State) (fn : ObjectId) (self : V) :
    List V → Option (Outcome Info V)
  | [.primitive (.text key)] => do
    let t := record s (.method self key)
    if fn = site.arrowId then arrow t fn
    else
      match ← lookup s fn with
      | .display => display site.arrowId site.strict t self
      | .strictGetter => none
      | .mark before answer =>
        let (_,entered) ← bindThis site.strict t self
        let u ← increment entered before
        return (.normal (.primitive (.big answer)),u)
  | [.primitive (.text key),v] => do
    guard (fn = site.arrowId + 1)
    dispatch s (← site.replacer) self key v
  | _ => none

def unpack (s : State) (id : ObjectId) : Option (Outcome Info JSONWrite.Prepared) := do
  let box ← slot s id
  return (.normal (.value (.primitive (.big box.value))),s)

def ops (site : Site) (s : State) : JSONSetup.Ops Info where
  writer := { JSONWriteHeap.world ⟨s.nodes,()⟩ with
    getV := getV site.arrowId
    callable := callable site s
    call := invoke site
    unbox := unpack }
  boxedKey _ _ := none
  boxedSpace _ _ := none

theorem wrapper_value (s : State) (origin : BigIntMethod.Origin) (z : Int) :
    let (id,t) := box origin s z
    unpack t id = some (.normal (.value (.primitive (.big z))),t) := by
  dsimp only
  have got : slot (box origin s z).2 (box origin s z).1 =
      some ⟨(box origin s z).1,origin,z⟩ := (boxed s origin z).2.2.1
  rw [unpack,got]
  rfl

theorem hook_call {site s callState fn self key out}
    (hook : lookup s fn = some .display) (different : fn ≠ site.arrowId)
    (ok : (ops site callState).writer.call s fn self [.primitive (.text key)] = some out) :
    Displayed site.arrowId site.strict (record s (.method self key)) self out := by
  apply displayed
  dsimp only [ops] at ok
  rw [invoke,ite_eq_right different,hook] at ok
  exact ok

theorem observed_mark {site s fn self key out before answer}
    (body : lookup s fn = some (.mark before answer)) (different : fn ≠ site.arrowId)
    (ok : invoke site s fn self [.primitive (.text key)] = some out) :
    ∃ thisArg entered u,
      bindThis site.strict (record s (.method self key)) self = some (thisArg,entered) ∧
      increment entered before = some u ∧
      out = (.normal (.primitive (.big answer)),u) ∧
      u.extra.counter = some (before+1) := by
  rw [invoke,ite_eq_right different,body] at ok
  dsimp only [Bind.bind,Option.bind] at ok
  obtain ⟨⟨thisArg,entered⟩,bound,ok⟩ := bind_some_iff.mp ok
  obtain ⟨u,step,last⟩ := bind_some_iff.mp ok
  exact ⟨thisArg,entered,u,bound,step,(Option.some.inj last).symm,(increments step).2.2.1⟩

theorem arrow_call (site : Site) (s start : State) (z : Int) (key : Text) (receiver : V) :
    let t := captured s site.arrowId (.primitive (.big z))
    (ops site start).writer.call t site.arrowId receiver [.primitive (.text key)] =
      some (.normal (.primitive (.text (GeneratorMeta.ascii "bigint"))),
        record t (.method receiver key)) := by
  dsimp only [ops]
  rw [invoke,ite_eq_left rfl,arrow]
  have got : capture (record (captured s site.arrowId (.primitive (.big z)))
      (.method receiver key)) site.arrowId = some (.primitive (.big z)) :=
    captured_this s site.arrowId _
  rw [got]

theorem replacer_value {s r self key v x u}
    (ok : dispatch s r self key v = some (.normal x,u)) (site : Site) (start : State) :
    JSONWrite.unpack (ops site start).writer x u =
      some (.normal (.value (.primitive (.big r.answer))),u) := by
  obtain ⟨_,a,t,h,supplied,step,last⟩ := dispatched ok
  cases last
  unfold supply at supplied
  split at supplied
  · cases supplied
    have preserves := (increments step).2.2.2.2
    change unpack _ _ = _
    unfold unpack slot
    rw [preserves]
    dsimp only [remember]
    rw [List.find?_cons,decide_eq_true (Eq.refl _)]
    rfl
  · cases supplied
    rfl

theorem after_replacer {site : Site} {start s : State} {frame : JSONWrite.Frame}
    {holder k child fuel t r self value x u}
    (replaced : dispatch t r self k value = some (.normal x,u))
    (unboxed : JSONWrite.unpack (ops site start).writer x u = some (.normal child,u))
    (prepared : JSONWrite.Prepare (ops site start).writer frame.settings.filter s holder k
      (.normal child,u)) :
    JSONWrite.Trace (ops site start).writer (fuel+1) frame s holder k (.typeError,u) := by
  rw [replacer_value replaced site start] at unboxed
  cases unboxed
  exact JSONWrite.bigint_after_conversion prepared

abbrev Answer := Outcome Info (Option Text)

def reserve (s : State) (r : Option Replacer) : V × State :=
  let (_,a) := s.allocate (Reviver.fresh 0)
  match r with
  | none => (.undef,a)
  | some _ =>
    let (id,t) := a.allocate (Reviver.fresh 0)
    (.object id,t)

def runRoot (strict : Bool) (s : State) (v : V) (r : Option Replacer) : Option Answer :=
  let (fn,t) := reserve s r
  JSONSetup.run (ops ⟨strict,s.nodes.length,r⟩ t) 2 0 t v fn .undef

def Serialized (strict : Bool) (s : State) (v : V) (r : Option Replacer) (out : Answer) :=
  let (fn,t) := reserve s r
  JSONSetup.Run (ops ⟨strict,s.nodes.length,r⟩ t) 2 0 t v fn .undef out

theorem serialized {strict s v r out} (ok : runRoot strict s v r = some out) :
    Serialized strict s v r out :=
  JSONSetup.run_iff.mp ok

end JsProof.Test262.JSONBigInt
