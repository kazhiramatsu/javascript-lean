import Test262SmStrictPutAction
import Test262SmStrictShrinkObserve
import Test262FunctionNewRealm

/-!
The argument array and callback state are threaded in execution order. TypeError identities are allocated in the disjoint harness heap. Null and undefined receivers fail only after the RHS closure is evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictPut
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

open SmStrictShrink (catches Caught caught)
open TryCatch (World)
open SmStrictReceiver (Frame)

def checkedErrors : Nat → World → Option World
  | 0,h => some h
  | n+1,h => do checkedErrors n (← catches h)

inductive Errors : Nat → World → World → Prop
  | empty : Errors 0 h h
  | next : Caught h u → Errors n u t → Errors (n+1) h t

theorem errors {n h t} (ok : checkedErrors n h = some t) : Errors n h t := by
  induction n generalizing h with
  | zero => cases ok;exact .empty
  | succ n ih =>
    obtain ⟨u,first,last⟩ := unpack ok
    exact .next (caught first) (ih last)

def body (b : Body) : ArrayBody.Action Unit := fun x h => do
  let a ← ordinary x "x" b.looseX h
  let b' ← ordinary x "key" b.looseK a
  let c ← denied x "x" (num b.strictX) b'
  let d ← denied x "key" (num b.strictK) c
  reflectCheck b x d

def Completed (b : Body) (x : V) (h t : Store) :=
  ∃ a u c d,
    Assignment.Executes (assignment false x "x" (num b.looseX.rhs)) h
      (.normal (num b.looseX.expected),a) ∧
    Assignment.Executes (assignment false x "key" (num b.looseK.rhs)) a
      (.normal (num b.looseK.expected),u) ∧
    Assignment.Executes (assignment true x "x" (num b.strictX)) u (.typeError,c) ∧
    Assignment.Executes (assignment true x "key" (num b.strictK)) c (.typeError,d) ∧
    Reflects b x d t

theorem completed {b x h t} (ok : body b x h = some t) : Completed b x h t := by
  obtain ⟨a,v,ok⟩ := unpack ok
  obtain ⟨u,w,ok⟩ := unpack ok
  obtain ⟨c,y,ok⟩ := unpack ok
  obtain ⟨d,z,r⟩ := unpack ok
  exact ⟨a,u,c,d,(passed v).1,(passed w).1,denied_iff.mp y,denied_iff.mp z,reflected r⟩

theorem every {b p t} (ok : Walk p (body b) t) {x} (seen : x ∈ p.values) :
    ∃ j u h, ArrayBody.active u j x ∧ Completed b x u.heap h := by
  obtain ⟨j,u,h,read,done⟩ := reached ok seen
  exact ⟨j,u,h,read,completed done⟩

-- The assigned closure is created after the hoisted local declaration.
-- Neither body runs. A property assignment here is not an identifier
-- initialization and contributes no inferred function name.
def closure (h : Store) := FunctionNew.ordinary (FunctionNew.ordinary h "bar" 0).2 "" 0

def call (x : V) (h : Store) : Option (Outcome Unit V) := do
  let (self,u) ← SmStrictReceiver.recv true h .strict x .explicit
  let (i,t) := closure u
  Assignment.run (assignment true self "insert" (.object i)) t

theorem entered (h : Store) (x : V) :
    Frame true h x x h ∧
    call x h = Assignment.run (assignment true x "insert" (.object (closure h).1)) (closure h).2 :=
  ⟨.exactValue,rfl⟩

theorem missing_after_rhs {x} (nil : Lineage.Nullish x) (h : Store) :
    call x h = some (.typeError,(closure h).2) :=
  Assignment.Property.null_after_rhs (base:=expr x) (index:=expr (str "insert"))
    (rhs:=expr (.object (closure h).1)) (h:=(closure h).2) (strict:=true) (hooks:=props) rfl rfl rfl nil

def nullCall (d : Values.Datum) (h : Store) : Option Store := do
  guard (decide (d = .undef) || decide (d = .null))
  let (.typeError,t) ← call (.primitive d) h | none
  pure t

theorem threw {d h t} (ok : nullCall d h = some t) :
    Frame true h (.primitive d) (.primitive d) h ∧ Lineage.Nullish (.primitive d) ∧
    call (.primitive d) h = some (.typeError,t) ∧ t = (closure h).2 := by
  obtain ⟨_,valid,ok⟩ := unpack ok
  have nil : Lineage.Nullish (.primitive d) := by
    have either : ∀ a b : Bool, (a || b) = true → a = true ∨ b = true := by
      intro a b hit
      cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl | cases hit
    rcases either _ _ (guarded valid) with yes | yes
    · rw [of_decide_eq_true yes];exact .inl rfl
    · rw [of_decide_eq_true yes];exact .inr rfl
  have res := missing_after_rhs nil h
  rw [res] at ok
  cases ok
  exact ⟨.exactValue,nil,res,rfl⟩

def create : Store → Option Store := fun h => do
  let (i,u) := h.allocate SmStrictReceiver.ordinaryObj
  let (.normal x,t) ← call (.object i) u | none
  let (.normal v,_) ← get calls t i (key "insert") (.object i) 1 | none
  guard (decide (v = x))
  pure t

theorem created {h t} (ok : create h = some t) :
    let (i,u) := h.allocate SmStrictReceiver.ordinaryObj
    ∃ x, Frame true u (.object i) (.object i) u ∧
      call (.object i) u = some (.normal x,t) ∧
      Get calls t i (key "insert") (.object i) 1 (.normal x,t) := by
  obtain ⟨⟨a,u⟩,hit,ok⟩ := unpack ok
  cases a with
  | normal x =>
    obtain ⟨⟨b,v⟩,read,ok⟩ := unpack ok
    cases b with
    | normal y =>
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases ok
      have e : y = x := of_decide_eq_true (guarded eq)
      cases e
      obtain ⟨_,step,p⟩ := get_iff.mpr read
      cases SmStrictReceiver.fixed p
      exact ⟨_,.exactValue,hit,_,step,p⟩
    | _ => cases ok
  | _ => cases ok

end JsProof.Test262.SmStrictPut
