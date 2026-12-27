import Test262FrameSyntax

/-! Read-only callback expressions. Numeric comparisons decline implicit
primitive conversions. Property reads resolve ordinary chains. The empty
constructor's prototype has a separate object identity. The host global
this value is visible for identity tests only. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.FrameScripts
open Objects Values ArrayCallback

structure Frame where
  params : List String
  entry : Entry

def Frame.lookup (f : Frame) (h : Realm) (name : String) : Option V :=
  match CallbackScripts.parameter name f.params f.entry.call.args with
  | some v => some v
  | none => FrameScripts.lookup h name

def read (h : Realm) (id : ObjectId) (k : Key) : Option V := do
  guard (id != global)
  let found ← search h id k h.nodes.length
  match found with
  | none => return .undef
  | some ⟨_,.data v ..⟩ => return v
  | _ => none

theorem read_get {h : Realm} {i : ObjectId} {k : Key} {v : V}
    (ok : read h i k = some v) (callbacks : Calls State) :
    get callbacks h i k (.object i) h.nodes.length = some (.normal v,h) := by
  unfold read at ok
  obtain ⟨_,_,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨found,hit,last⟩ := Assign.bind_some_iff.mp tail
  rw [Objects.get,hit]
  cases found with
  | none => cases last; rfl
  | some pair =>
    obtain ⟨i,d⟩ := pair
    cases d with
    | data => cases last; rfl
    | accessor => cases last

def Subject.eval (f : Frame) (h : Realm) : Subject → Option V
  | .name id => f.lookup h id
  | .receiver => some f.entry.receiver
  | .arguments => some (.object f.entry.arguments)
  | .arg i => read h f.entry.arguments (Assign.indexKey i)
  | .evaluator => some (.object evalId)
  | .intrinsic item => some (.object item.id)

def asIndex (v : V) : Option Key := do
  let .primitive (.number n) := v | none
  return Assign.indexKey (← SearchScripts.naturalIndex n)

def Property.eval (f : Frame) (h : Realm) : Property → Option Key
  | .simple (.key k) => some k
  | .simple (.variableIndex id) => do asIndex (← f.lookup h id)
  | .arg i => do asIndex (← Subject.eval f h (.arg i))

def brandedTag (h : Realm) (i : ObjectId) : Option String := do
  guard (i != global)
  if h.extra.arguments.contains i then return "Arguments"
  let o ← h.node i
  if o.prototype == some Brand.date.prototype then return "Date"
  if o.prototype == some Brand.regexp.prototype then return "RegExp"
  if [Brand.error,Brand.rangeError,Brand.evalError].any (fun b => o.prototype == some b.prototype)
    then return "Error"
  return CallbackScripts.tag (effects h) (.object i)

def tag (h : Realm) (v : V) : Option V := do
  let name ← match v with
    | .object i => brandedTag h i
    | _ => pure (CallbackScripts.tag (effects h) v)
  return CallbackScripts.stringValue ("[object " ++ name ++ "]")

def payload : Datum → Bool
  | .number _ | .text _ | .flag _ => true
  | _ => false

def valueOf (h : Realm) (v : V) : Option V := do
  let d ← match v with
    | .primitive d => pure d
    | .object i => JoinScripts.wrapper (effects h) i
    | _ => none
  guard (payload d)
  return .primitive d

theorem wrapper_added {h t : Realm} (j : ObjectId) (d : Datum)
    (stored : t.extra = remember h.extra j (.primitive d)) :
    JoinScripts.wrapper (effects t) j = some d := by
  change ((t.extra.base.wrappers.find? (fun p => p.1 == j)).map Prod.snd) = some d
  rw [stored]
  change ((List.find? (fun p : ObjectId × Datum => p.1 == j)
    ((j,d) :: h.extra.base.wrappers)).map Prod.snd) = _
  rw [List.find?_cons]
  change (match (j == j) with
    | true => some (j,d)
    | false => List.find? (fun p => p.1 == j) h.extra.base.wrappers).map Prod.snd = _
  rw [show (j == j) = true from Nat.beq_refl j]
  rfl

theorem primitive_valueOf (h : Realm) {d : Datum} (supported : payload d = true) :
    valueOf h (.primitive d) = some (.primitive d) := by
  cases d <;> first | rfl | cases supported

theorem wrapped_valueOf {t : Realm} {j : ObjectId} {d : Datum}
    (hit : JoinScripts.wrapper (effects t) j = some d) (supported : payload d = true) :
    valueOf t (.object j) = some (.primitive d) := by
  rw [valueOf,hit]
  exact primitive_valueOf t supported

theorem bound_valueOf {h t : Realm} {d : Datum} {strict : Bool} {receiver : V}
    (ok : BindsThis box global h strict (.primitive d) receiver t) (supported : payload d = true) :
    valueOf t receiver = some (.primitive d) := by
  cases strict with
  | true =>
    have eq := bindThis_iff.mpr ok
    rw [strict_this] at eq
    cases eq
    exact primitive_valueOf h supported
  | false =>
    have eligible : boxable (.primitive d) = true := by cases d <;> first | rfl | cases supported
    obtain ⟨j,_,eq,_,_,_,stored⟩ := wrapper_fresh eligible ok
    rw [eq]
    exact wrapped_valueOf (wrapper_added (h := h) _ _ stored) supported

def instanceOf (h : Realm) (p : ObjectId) : V → Option Bool
  | .object i => if i == global then none else ArrayScripts.inherited (project h) p i
  | _ => some false

def Operand.eval (f : Frame) (h : Realm) : Operand → Option V
  | .scalar s => do return .primitive (← s.eval)
  | .subject base => base.eval f h
  | .read base prop => do
    let .object i ← base.eval f h | none
    FrameScripts.read h i (← prop.eval f h)
  | .valueOf base => do FrameScripts.valueOf h (← base.eval f h)
  | .tag base => do FrameScripts.tag h (← base.eval f h)
  | .typeOf base => do
    return CallbackScripts.stringValue (CallbackScripts.typeName (effects h) (← base.eval f h))

def Test.eval (f : Frame) (h : Realm) : Test → Option V
  | .leaf value => value.eval f h
  | .binary op left right => do
    let x ← left.eval f h
    let y ← right.eval f h
    match op with
    | .strict _ | .add => op.eval x y
    | _ =>
      let .primitive (.number _) := x | none
      let .primitive (.number _) := y | none
      op.eval x y
  | .instanceOf base p => do return boolean (← FrameScripts.instanceOf h p (← base.eval f h))

def Part.eval (f : Frame) (h : Realm) (part : Part) : Option V := do
  let v ← part.test.eval f h
  return if part.negate then boolean (!truth v) else v

def conjunction (f : Frame) (h : Realm) (v : V) : List Part → Option V
  | [] => some v
  | next :: rest => if truth v then do conjunction f h (← next.eval f h) rest else some v

def Formula.eval (f : Frame) (h : Realm) (e : Formula) : Option V := do
  conjunction f h (← e.first.eval f h) e.rest

theorem short_circuit (f : Frame) (h : Realm) {v : V} (no : truth v = false) (rest : List Part) :
    conjunction f h v rest = some v := by
  cases rest with
  | nil => rfl
  | cons => rw [conjunction,no]; rfl

end JsProof.Test262.FrameScripts
