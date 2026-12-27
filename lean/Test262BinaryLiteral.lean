import Test262BinaryStore

/-!
The object exists before initializer values are evaluated. Each step
defines an own data property, including a key shared with the prototype.
The body of a function-valued property runs only when it is called.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

def createFunction (h : World) (body : Closure) : Step :=
  let (v,t) := generate h body
  done t v

def fieldExpression (h : World) : FieldValue → Step
  | .constant v => done h v
  | .emptyObject => done (makeObject h []).2 (makeObject h []).1
  | .method c => createFunction h c
  | .variableRef x => reference h x

def defineField (h : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  let o ← h.node i
  return h.setNode i (o.put k (.fresh v))

def fill (i : ObjectId) : Fields → World → Step
  | [],h => done h (.object i)
  | (k,expr)::more,h =>
    forward (fieldExpression h expr) fun v t => do
      fill i more (← defineField t i k v)

def literal (h : World) (fields : Fields) : Step :=
  let (i,t) := h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  fill i fields t

-- The immediate functions cannot inspect their own identity, this or
-- arguments. Their captured write precedes object construction or throw.
def immediateObject (h : World) (update : String × Text) (k : Key) (c : Closure) : Step := do
  let t ← appendTrace h update.1 update.2
  literal t [(k,.method c)]

def immediateThrow (h : World) (update : String × Text) (v : Delivery) : Step :=
  lift (Closure.run ⟨true,v,some update,none⟩ .undef h)

theorem before_object (bound : lookup h x = some (.primitive (.text old))) :
    immediateObject h (x,more) k c =
      literal (put h x (.primitive (.text (old ++ more)))) [(k,.method c)] := by
  change (appendTrace h x more >>= _) = _
  rw [writes bound]
  rfl

theorem before_throw (bound : lookup h x = some (.primitive (.text old))) :
    immediateThrow h (x,more) (.value v) =
      fail (put h x (.primitive (.text (old ++ more)))) (.thrown v) := by
  rw [immediateThrow,trace_throw bound]
  rfl

def callFree (strict : Bool) (v : V) (h : World) : Step := do
  let .object i := v | fail h .typeError
  let c ← findBody h i
  -- A non-strict free function with an observable global this requires
  -- a global object model. No supported body can otherwise read it.
  if !strict && (c.result matches .receiver) then none
  else lift (execute h i .undef [])

inductive Initialized (i : ObjectId) : Fields → World → World → Prop where
  | done : Initialized i [] h h
  | field : fieldExpression h x = some (.ok v,t) → defineField t i k v = some u →
      Initialized i more u w → Initialized i ((k,x)::more) h w

theorem initialized (ok : fill i fields h = some (.ok v,w)) :
    v = .object i ∧ Initialized i fields h w := by
  induction fields generalizing h with
  | nil => cases ok; exact ⟨rfl,.done⟩
  | cons head more ih =>
    obtain ⟨k,x⟩ := head
    rw [fill] at ok
    cases ev : fieldExpression h x with
    | none => rw [ev] at ok; cases ok
    | some pair =>
      obtain ⟨r,t⟩ := pair
      rw [ev] at ok
      cases r with
      | error => cases ok
      | ok a =>
        change (defineField t i k a >>= fill i more) = _ at ok
        cases set : defineField t i k a with
        | none => rw [set] at ok; cases ok
        | some u =>
          rw [set] at ok
          obtain ⟨result,rest⟩ := ih ok
          exact ⟨result,.field ev set rest⟩

theorem Initialized.run (trace : Initialized i fields h w) :
    fill i fields h = some (.ok (.object i),w) := by
  induction trace with
  | done => rfl
  | field ev effect _ ih =>
    rw [fill,ev]
    dsimp only [forward]
    rw [effect]
    exact ih

theorem initialized_iff :
    fill i fields h = some (.ok v,w) ↔ v = .object i ∧ Initialized i fields h w := by
  refine ⟨initialized,?_⟩
  rintro ⟨rfl,trace⟩
  exact trace.run

end JsProof.Test262.BinaryScript
