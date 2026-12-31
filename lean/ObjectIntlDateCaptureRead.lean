import ObjectIntlDateAccess

/-!
The date fields have ordinary data descriptors, either own and enumerable,
inherited, or own with all three attributes false. Every read uses the
original receiver. No enumerable-key enumeration enters the options path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateCapture
open Values (Text)
open Options (ascii field)

inductive Shape where
  | literal | inherited | hidden
  deriving Repr, Lean.ToExpr, DecidableEq

structure Request where
  month : Text
  day : Text
  deriving Repr, Lean.ToExpr, DecidableEq

def string (s : Text) := Value.primitive (.text s)

def descriptor (ordinary : Bool) (s : Text) :=
  Descriptor.data (string s) ordinary ordinary ordinary

def table (b : Bool) (q : Request) : Object :=
  (({prototype:=some 0} : Object).put (field "month") (descriptor b q.month)).put
    (field "day") (descriptor b q.day)

def data (q : Request) : Shape → Heap Unit
  | .inherited => ⟨[{},{prototype:=some 2},table true q],()⟩
  | .hidden => ⟨[{},table false q],()⟩
  | .literal => ⟨[{},table true q],()⟩

def selected (q : Request) (key : Key) : Option Text :=
  if key = field "day" then some q.day else
  if key = field "month" then some q.month else none

def answer (q : Request) (key : Key) := ((selected q key).map string).getD .undef

theorem fields (b : Bool) (q : Request) (k : Key) :
    (table b q).own k = (selected q k).map (descriptor b) := by
  by_cases day : k = field "day"
  · rw [table,selected,ite_eq_left day,day,Object.own_put]
    rfl
  rw [table,selected,ite_eq_right day,Object.own_put_other _ day]
  by_cases month : k = field "month"
  · rw [ite_eq_left month,month,Object.own_put]
    rfl
  rw [ite_eq_right month,Object.own_put_other _ month]
  rfl

theorem received (call : Calls Unit) (q : Request) (s : Shape) (k : Key) :
    Get call (data q s) 1 k (.object 1) 3 (.normal (answer q k),data q s) := by
  have ord := fields true q k
  have hidden := fields false q k
  unfold answer
  cases eq : selected q k with
  | none =>
    rw [eq] at ord hidden
    cases s with
    | inherited =>
      exact ⟨none,.parent (o:={prototype:=some 2}) rfl rfl rfl (.parent rfl ord rfl
        (.missing (o:={}) rfl rfl rfl)),.absent⟩
    | hidden => exact ⟨none,.parent rfl hidden rfl (.missing (o:={}) rfl rfl rfl),.absent⟩
    | literal => exact ⟨none,.parent rfl ord rfl (.missing (o:={}) rfl rfl rfl),.absent⟩
  | some v =>
    rw [eq] at ord hidden
    cases s with
    | inherited =>
      exact ⟨some ⟨2,descriptor true v⟩,.parent (o:={prototype:=some 2}) rfl rfl rfl
        (.own rfl ord),.data⟩
    | hidden => exact ⟨some ⟨1,descriptor false v⟩,.own rfl hidden,.data⟩
    | literal => exact ⟨some ⟨1,descriptor true v⟩,.own rfl ord,.data⟩

inductive Walk (call : Calls Unit) (q : Request) (s : Shape) : List String → Prop where
  | done : Walk call q s []
  | next : Get call (data q s) 1 (field k) (.object 1) 3
      (.normal (answer q (field k)),data q s) →
      Walk call q s rest → Walk call q s (k::rest)

theorem walk (call : Calls Unit) (q : Request) (s : Shape) (ks : List String) :
    Walk call q s ks := by
  induction ks with
  | nil => exact .done
  | cons k ks ih => exact .next (received ..) ih

theorem observed (call : Calls Unit) (q : Request) :
    Get call (data q .literal) 1 (field "month") (.object 1) 3
      (.normal (string q.month),data q .literal) ∧
    Get call (data q .literal) 1 (field "day") (.object 1) 3
      (.normal (string q.day),data q .literal) :=
  ⟨received call q .literal (field "month"),received call q .literal (field "day")⟩

end JsProof.Objects.Intl.DateCapture
