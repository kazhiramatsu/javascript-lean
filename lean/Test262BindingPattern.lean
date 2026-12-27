import Test262BindingIterator
import Test262BindingKeys

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
BindingInitialization and IteratorBindingInitialization. A default is
evaluated only after a read returns undefined. An object rest binding
enumerates own keys, excludes previously used names, re-reads the value
and installs an ordinary data property, even for an accessor source.
-/

def keyOf : Property → Action Key
  | .key k => pure k
  | .computed expr => do convertedKey (← expression "" expr)

def copy (source : Nat) (excluded : List Key) : Fields → Action Fields
  | [] => pure []
  | (key, field) :: rest => do
    if excluded.contains key || !field.visible then return ← copy source excluded rest
    let value ← readField source key field
    log (.copy key)
    let tail ← copy source excluded rest
    return (key,.data value true) :: tail

def copyData (v : Value) (excluded : List Key) : Action Value := do
  let .obj source := v | unsupported
  let .object fields ← cellAt source | unsupported
  let out ← copy source excluded (ordered fields)
  allocate (.object out)

abbrev BindValue := Pattern → Value → Action Unit

def bindProperties (recur : BindValue) (input : Value) : List Pattern → List Key → Action Unit
  | [], _ => pure ()
  | [.rest rest], seen => do recur rest (← copyData input seen)
  | .property p target :: tail, seen => do
    let key ← keyOf p
    let v ← property input key
    recur target v
    bindProperties recur input tail (key :: seen)
  | _, _ => unsupported

def readItem (read : Bool) (c : Cursor) : Action (Value × Cursor) := do
  match ← step read c with
  | none => return (.undef, .done)
  | some out => return out

def bindItems (recur : BindValue) : List Pattern → Cursor → Action Unit
  | [], current => close current
  | [.rest target], current => do
    let vs ← restValues current
    let v ← allocate (.array vs)
    recur target v
  | .hole :: tail, current => do
    let (_, next) ← readItem false current
    bindItems recur tail next
  | p :: tail, current => do
    let (v, next) ← readItem true current
    protect next (recur p v) (bindItems recur tail next)

def targetName : Pattern → String
  | .bind x => x
  | _ => ""

def choose (p : Pattern) (init : Expr) : Value → Action Value
  | .undef => expression (targetName p) init
  | v => pure v

def bindPattern : Nat → BindValue
  | 0, _, _ => unsupported
  | _+1, .bind x, v => initLocal x v
  | n+1, .fallback p init, v => do bindPattern n p (← choose p init v)
  | n+1, .array items, v => do bindItems (bindPattern n) items (← acquire v)
  | n+1, .object items, v =>
    match v with
    | .undef | .null => failWith .typeError
    | _ => bindProperties (bindPattern n) v items []
  | _+1, _, _ => unsupported

def bindValue := bindPattern 24

theorem present_no_default (p : Pattern) (init : Expr) (v : Value) (h : v ≠ .undef) :
    choose p init v = pure v := by
  cases v <;> first | rfl | contradiction

theorem missing_chooses (p : Pattern) (init : Expr) :
    choose p init .undef = expression (targetName p) init := rfl

theorem fallback_preserves (p : Pattern) (init : Expr) (v : Value) (h : v ≠ .undef)
    (s : State) (n : Nat) :
    (bindPattern (n+1) (.fallback p init) v).run s = (bindPattern n p v).run s := by
  rw [bindPattern, present_no_default p init v h]
  rfl

theorem fallback_error (p : Pattern) (init : Expr) {s e t}
    (h : (expression (targetName p) init).run s = some (.error e,t)) (n : Nat) :
    (bindPattern (n+1) (.fallback p init) .undef).run s = some (.error e,t) := by
  rw [bindPattern, missing_chooses]
  exact abrupt_bind h _

theorem empty_object_no_read (s : State) (n id : Nat) :
    (bindPattern (n+1) (.object []) (.obj id)).run s = some (.ok (),s) := rfl

theorem empty_array_closes (f : BindValue) (it : Cursor) :
    bindItems f [] it = close it := rfl

theorem no_close_after_step_error (s : State) (e : Error) (method : ReturnMethod)
    (f : BindValue) (x : String) (rest : List Pattern) :
    (bindItems f (.bind x :: rest) (.custom (.raise e) method)).run s =
      some (.error e,(s.push (.step true)).push (.interrupt e)) := rfl

theorem close_after_binding_error (s : State) (f : BindValue) (x : String) (rest : List Pattern)
    (v : Value) (vs : List Value) {e t}
    (bad : (f (.bind x) v).run (s.push (.step true)) = some (.error e,t)) :
    (bindItems f (.bind x :: rest) (.array (v :: vs))).run s =
      some (.error e,t.push .close) := by
  exact protected_throw (c := .array vs) bad rfl _

theorem skip_excluded (source : Nat) (key : Key) (field : Field) (keys : List Key)
    (rest : Fields) (h : keys.contains key = true) :
    copy source keys ((key,field) :: rest) = copy source keys rest := by
  rw [copy, h]
  rfl

theorem skip_hidden (source : Nat) (key : Key) (field : Field) (keys : List Key)
    (rest : Fields) (h : field.visible = false) :
    copy source keys ((key,field) :: rest) = copy source keys rest := by
  rw [copy, h]
  cases keys.contains key <;> rfl

end JsProof.Test262.Destructuring
