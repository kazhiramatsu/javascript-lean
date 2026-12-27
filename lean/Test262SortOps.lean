import Test262SortEffects

/-! Resolve inherited descriptors before invoking either accessor. An
unsupported function body is refused, including on a negative test. The
total extension is used only to connect successful partial calls to the
ordinary object proof rules. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SortScripts
open Objects ArraySort

def getter (env : Context) (h : Realm) (i id : ObjectId) : Option (Outcome State V) := do
  let .getter effects result ← resolve env id | none
  readClosure (SearchEffects.note h id (.object i)) i effects result

def setter (env : Context) (h : Realm) (i id : ObjectId) (v : V) : Option (Outcome State Unit) := do
  let .setter effects fault ← resolve env id | none
  writeClosure (SearchEffects.note h id (.object i)) i v effects fault

def calls (env : Context) : Calls State := fun id receiver args h =>
  match receiver,args with
  | .object i,[] => (getter env h i id).getD (.typeError,h)
  | .object i,[v] => Outcome.map (fun _ => .undef) ((setter env h i id v).getD (.typeError,h))
  | _,_ => (.typeError,h)

def read (env : Context) (h : Realm) (i : ObjectId) : Option Descriptor → Option (Outcome State V)
  | none | some (.accessor none ..) => some (.normal .undef,h)
  | some (.data v ..) => some (.normal v,h)
  | some (.accessor (some id) ..) => getter env h i id

def get (env : Context) (h : Realm) (i : ObjectId) (k : Key) : Option (Outcome State V) :=
  (search h i k h.nodes.length).bind fun hit => read env h i (hit.map Found.descriptor)

def put (env : Context) (h : Realm) (i : ObjectId) (k : Key) (v : V) :
    Option (Outcome State Unit) := do
  match ← search h i k h.nodes.length with
  | some ⟨_,.accessor _ (some id) ..⟩ => setter env h i id v
  | _ => EditScripts.put h i k v

def comparison (print : Printer) (env : Context) (h : Realm) : V → Option (Option Keyer)
  | .primitive .undef => some (some (textKey print))
  | .object id => do
    match resolve env id with
    | some .ties => return some tieKey
    | some (.difference descending) => return some (numericKey descending)
    | some _ => none
    | none =>
      guard (ArrayScripts.isArray (SearchEffects.project h) id ||
        SearchEffects.ordinary h id || (JoinScripts.wrapper h id).isSome)
      return none
  | _ => some none

def ops (print : Printer) (env : Context) : Ops State :=
  let base := { JoinScripts.base with get := get env }
  let edit := { EditScripts.ops with base := base, put := put env }
  ⟨{ RangeScripts.ops with edit := edit }, comparison print env⟩

variable {env : Context} {h : Realm} {i id owner : ObjectId} {v : V} {k : Key}
  {d : Option Descriptor} {out : Outcome State V} {tr : Outcome State Unit}
  {g s : Option ObjectId} {enumerable configurable : Bool}

theorem read_sound (ok : read env h i d = some out) :
    readDescriptor (calls env) h (.object i) d = out := by
  cases d with
  | none => cases ok; rfl
  | some descriptor =>
    cases descriptor with
    | data => cases ok; rfl
    | accessor g =>
      cases g with
      | none => cases ok; rfl
      | some id =>
        change getter env h i id = some out at ok
        change (getter env h i id).getD _ = _
        rw [ok]; rfl

theorem get_sound (ok : get env h i k = some out) :
    Get (calls env) h i k (.object i) h.nodes.length out := by
  obtain ⟨hit,found,ran⟩ := Assign.bind_some_iff.mp ok
  rw [get_iff,Objects.get,found]
  exact congrArg some (read_sound ran)

theorem getter_receiver (found : search h i k h.nodes.length =
    some (some ⟨owner,.accessor (some id) s enumerable configurable⟩)) :
    get env h i k = getter env h i id := by rw [get,found]; rfl

theorem setter_receiver (found : search h i k h.nodes.length =
    some (some ⟨owner,.accessor g (some id) enumerable configurable⟩)) :
    put env h i k v = setter env h i id v := by rw [put,found]; rfl

theorem setter_sound (found : search h i k h.nodes.length =
    some (some ⟨owner,.accessor g (some id) enumerable configurable⟩))
    (ok : put env h i k v = some tr) :
    Objects.Set (calls env) h i k v (.object i) h.nodes.length (Outcome.map (fun _ => true) tr) := by
  rw [setter_receiver found] at ok
  rw [set_iff,Objects.set,found]
  change some (Outcome.map (fun _ => true)
    (Outcome.map (fun _ => Value.undef) ((setter env h i id v).getD (.typeError,h)))) = _
  rw [ok]
  obtain ⟨reply,t⟩ := tr
  cases reply <;> rfl

end JsProof.Test262.SortScripts
