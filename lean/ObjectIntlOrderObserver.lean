import ObjectIntlOrderTrace
import ObjectProxyDispatch

/-!
A propertyBagObserver projection for ordinary primitive data properties.
The target, proxy, handler and trap occupy slots 0–3. Slots 4–8 are
private to the conversion of one returned observer object, following
Test262TemporalObservedTrap. Only the log and primitive value escape.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Observer
open Values (Text)
inductive Entry where
  | absent | text (units : Text) | three | yes
  deriving Repr, Lean.ToExpr

def Entry.value : Entry → Value
  | .absent => .undef
  | .text v => .primitive (.text v)
  | .three => .primitive (.number (.ofNat 3))
  | .yes => .primitive (.flag true)

def Entry.proxy : Entry → Value
  | .absent => .undef
  | _ => .object 4

abbrev Bag := List (String × Entry)
def lookup (k : Key) : Bag → Option Entry
  | [] => none
  | (f,v)::xs => if k = field f then some v else lookup k xs

def lookupAt (b : Bag) (k : String) := (lookup (field k) b).getD .absent

def table : Bag → Object
  | [] => {}
  | (f,v)::xs => (table xs).put (field f) (.fresh v.value)

theorem own (b : Bag) (k : Key) :
    (table b).own k = (lookup k b).map (fun v => .fresh v.value) := by
  induction b with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨f,v⟩ := pair
    by_cases same : k = field f
    · subst k
      rw [table,Object.own_put,lookup,ite_eq_left rfl]
      rfl
    · rw [table,Object.own_put_other _ same,lookup,ite_eq_right same,ih]

theorem no_parent (b : Bag) : (table b).prototype = none := by
  induction b with
  | nil => rfl
  | cons pair rest ih => cases pair; exact ih

inductive Event where
  | read (name : Text)
  | getter (name : Text) (hint : Conversion.Hint)
  | called (name : Text) (hint : Conversion.Hint)

structure State where
  events : List Event := []
  current : Text := []
  captured : Value := .undef

abbrev Store := Heap State
def wrap : Object :=
  {properties:=[(Conversion.valueOfKey,.accessor (some 5) none true true),
                (Conversion.toStringKey,.accessor (some 6) none true true)]}

def realm (b : Bag) (st : State) : Store :=
  ⟨[table b,{},{},{},wrap,{},{},{},{}],st⟩

def add (st : State) (e : Event) : State := {st with events:=st.events ++ [e]}
def push (h : Store) (e : Event) := {h with extra:=add h.extra e}

def getter : Calls State := fun id self args h =>
  match id,self,args with
  | 5,.object 4,[] => (.normal (.object 7),push h (.getter h.extra.current .number))
  | 6,.object 4,[] => (.normal (.object 8),push h (.getter h.extra.current .string))
  | _,_,_ => (.typeError,h)

def lift : Value → Value
  | .primitive .undef => .undef
  | _ => .object 4

def trap (h : Store) (k : Key) (receiver : Value) : Outcome State Value :=
  match k with
  | .symbol _ => (.typeError,h)
  | .string path =>
    let t := push h (.read path)
    match get getter t 0 k receiver 1 with
    | some (.normal v,u) => (.normal (lift v),{u with extra:=⟨u.extra.events,path,v⟩})
    | _ => (.typeError,t)

def hooks : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i = 1 then .live 0 2 else .ordinary
    lookup := fun h i method => match i,method with
      | 2,.read => (.normal (some 3),h)
      | _,_ => (.typeError,h)
    read := fun h id handler target key receiver =>
      match id,handler,target with
      | 3,2,0 => trap h key receiver
      | _,_,_ => (.typeError,h)}

def afterGet (st : State) (k : String) (entry : Entry) : State :=
  ⟨st.events ++ [.read (ascii k)],ascii k,entry.value⟩

end JsProof.Objects.Intl.Options.Observer
