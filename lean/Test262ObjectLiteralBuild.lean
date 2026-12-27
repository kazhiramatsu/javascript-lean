import Test262ObjectLiteralDefine
import Test262ObjectLiteralRead

/-!
The object is allocated before evaluating its entries. Each definition
reads the store returned by its predecessor. The trace retains the
original computed bit, the distinct accessor closure and the update
made to an existing descriptor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

def fresh (h : Store) : ObjectId × Store :=
  let (i,t) := h.allocate ordinary
  (i,{t with extra.literals := i :: h.extra.literals})

theorem fresh_spec (h : Store) :
    h.node (fresh h).1 = none ∧ (fresh h).2.node (fresh h).1 = some ordinary ∧
    ∀ j obj, h.node j = some obj → (fresh h).2.node j = some obj :=
  ⟨h.allocate_fresh ordinary,h.node_allocate ordinary,fun _ _ ok => Heap.allocate_preserves ok _⟩

def newCallback (h : Store) (body : Body) : ObjectId × Store :=
  let (f,t) := h.allocate {}
  (f,{t with extra.callbacks := (f,body) :: h.extra.callbacks})

theorem newCallback_spec (h : Store) (b : Body) :
    h.node (newCallback h b).1 = none ∧
    callback (newCallback h b).2 (newCallback h b).1 = some b := by
  refine ⟨h.allocate_fresh {},?_⟩
  change ((h.nodes.length,b) :: h.extra.callbacks).lookup h.nodes.length = some b
  change (match Nat.beq h.nodes.length h.nodes.length with
    | true => some b
    | false => h.extra.callbacks.lookup h.nodes.length) = some b
  rw [Nat.beq_refl]

def anonymous (h : Store) (direct : Bool) : V × Store :=
  let (i,t) := h.allocate {}
  let e := {h.extra with anonymous := i :: h.extra.anonymous}
  let e := if direct then {e with nameless := i :: h.extra.nameless} else e
  (.object i,{t with extra := e})

def Source.create (h : Store) (direct : Bool) : Source → Option (V × Store)
  | .ref r => do return (← r.eval h none .undef,h)
  | .anonymous => some (ObjectLiteral.anonymous h direct)
  | .symbol _ => some (.symbol h.extra.symbolCount,{h with extra.symbolCount := h.extra.symbolCount+1})
  | .object => some (.object (fresh h).1,(fresh h).2)

theorem prototype_no_inference (h : Store) :
    Source.create h true .anonymous = some (anonymous h true) ∧
    (anonymous h true).1 = .object h.nodes.length ∧
    (anonymous h true).2.extra.nameless = h.nodes.length :: h.extra.nameless ∧
    (anonymous h false).2.extra.nameless = h.extra.nameless := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def Body.delta (b : Body) (f : ObjectId) : Delta :=
  if b.argument.isSome then .setter f else .getter f

def Entry.run (h : Store) (i : ObjectId) : Entry → Option Store
  | .shorthand x => do
    let v ← lookup h x
    put h i (unitCodes x) (.data v)
  | .accessor k body =>
    let (f,t) := newCallback h body
    put t i k (body.delta f)
  | .data c k src => do
    let direct := (Entry.data c k src).prototype
    let (v,t) ← src.create h direct
    if direct then ObjectLiteral.prototype t i v else put t i k (.data v)

inductive Installed (h : Store) (i : ObjectId) : Entry → Store → Prop where
  | shorthand : lookup h x = some v →
      Defined h i (unitCodes x) (.data v) t → Installed h i (.shorthand x) t
  | accessor : newCallback h b = (f,a) → callback a f = some b →
      Defined a i k (b.delta f) t → Installed h i (.accessor k b) t
  | data : (Entry.data c k src).prototype = false → src.create h false = some (v,a) →
      Defined a i k (.data v) t → Installed h i (.data c k src) t
  | proto : (Entry.data c k src).prototype = true → src.create h true = some (v,a) →
      Prototype a i v t → Installed h i (.data c k src) t

theorem Entry.run_sound {h i e t} (ok : Entry.run h i e = some t) : Installed h i e t := by
  cases e with
  | shorthand x =>
    rw [Entry.run] at ok
    obtain ⟨v,found,put⟩ := Defaults.splitBind ok
    exact .shorthand found (put_sound put)
  | accessor k b => exact .accessor rfl (newCallback_spec h b).2 (put_sound ok)
  | data c k src =>
    rw [Entry.run] at ok
    obtain ⟨⟨v,a⟩,made,ok⟩ := Defaults.splitBind ok
    cases direct : (Entry.data c k src).prototype with
    | true =>
      rw [direct] at made ok
      exact .proto direct made (prototype_sound ok)
    | false =>
      rw [direct] at made ok
      exact .data direct made (put_sound ok)

def entries (h : Store) (i : ObjectId) : Literal → Option Store
  | [] => some h
  | e::es => do entries (← e.run h i) i es

inductive Sequence (i : ObjectId) : Store → Literal → Store → Prop where
  | nil : Sequence i h [] h
  | cons : Installed h i e a → Sequence i a rest t → Sequence i h (e::rest) t

theorem entries_sound {h i es t} (ok : entries h i es = some t) : Sequence i h es t := by
  induction es generalizing h with
  | nil => cases ok; exact .nil
  | cons e es ih =>
    rw [entries] at ok
    obtain ⟨a,done,ran⟩ := Defaults.splitBind ok
    exact .cons (Entry.run_sound done) (ih ran)

def build (h : Store) (es : Literal) : Option (V × Store) := do
  guard (validLiteral es)
  let (i,a) := fresh h
  return (.object i,← entries a i es)

def Built (h : Store) (es : Literal) (v : V) (t : Store) : Prop :=
  (es.filter Entry.prototype).length ≤ 1 ∧ v = .object (fresh h).1 ∧
    Sequence (fresh h).1 (fresh h).2 es t

theorem build_sound {h es v t} (ok : build h es = some (v,t)) : Built h es v t := by
  rw [build] at ok
  obtain ⟨_,valid,ok⟩ := Defaults.splitBind ok
  obtain ⟨a,ran,ok⟩ := Defaults.splitBind ok
  cases ok
  exact ⟨of_decide_eq_true (allowed valid),rfl,entries_sound ran⟩

def evaluate (h : Store) (code : Text) : Option (V × Store) := do
  let inner ← parseInner code
  let (v,a) ← build h inner.entries
  match inner.form with
  | .assignment x => return (v,← bind a x v)
  | .grouped => return (v,a)

def Evaluated (h : Store) (code : Text) (v : V) (t : Store) : Prop :=
  ∃ ts inner a, (decoded code).map Char.toNat = code ∧
    scan (code.length+1) false (decoded code) = some ts ∧ Read.inner ts = some inner ∧
    Built h inner.entries v a ∧ match inner.form with
      | .assignment x => bind a x v = some t ∧ lookup t x = some v
      | .grouped => t = a

theorem evaluate_sound {h code v t} (ok : evaluate h code = some (v,t)) : Evaluated h code v t := by
  rw [evaluate] at ok
  obtain ⟨inner,decoded,ok⟩ := Defaults.splitBind ok
  obtain ⟨⟨w,a⟩,made,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,exactText,ts,lexed,parsed⟩ := inner_source decoded
  cases kind : inner.form with
  | assignment x =>
    rw [kind] at ok
    obtain ⟨_,stored,ok⟩ := Defaults.splitBind ok
    cases ok
    refine ⟨ts,inner,a,exactText,lexed,parsed,build_sound made,?_⟩
    rw [kind]
    obtain ⟨_,_,_,_,_,read,_⟩ := written stored
    exact ⟨stored,read⟩
  | grouped =>
    rw [kind] at ok
    cases ok
    refine ⟨ts,inner,t,exactText,lexed,parsed,build_sound made,?_⟩
    rw [kind]
end JsProof.Test262.ObjectLiteral
