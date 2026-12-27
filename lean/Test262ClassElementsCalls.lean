import Test262ClassElementsSyntax
import Test262ClassGeneratorLaws

/-!
Synchronous generator expressions use the original start/next rules.
A return array of private fields performs the first read through the
method closure, then reads every remaining field in that same frame.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Elements
open Values Objects

def resumeOne (h : Store) (i : Invocation) : Option (Datum × Store) := do
  let (id,start) ← Generators.start h i
  let (.normal ⟨v,false⟩,after) ← Generators.next (applyCode 1) start id | none
  return (v,after)

private theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem resumed {h i v after} (ok : resumeOne h i = some (v,after)) :
    ∃ id start a, Generators.start h i = some (id,start) ∧
      h.node id = none ∧ Generators.status start id = some (.suspendedStart a) ∧
      (∀ address, findSlot start address = findSlot h address) ∧
      Generators.next (applyCode 1) start id = some (.normal ⟨v,false⟩,after) := by
  unfold resumeOne at ok
  obtain ⟨⟨id,start⟩,created,more⟩ := splitBind ok
  obtain ⟨a,fresh,suspended,_,same⟩ := Generators.start_unchanged created
  obtain ⟨⟨out,heap⟩,step,done⟩ := splitBind more
  refine ⟨id,start,a,created,fresh,suspended,same,?_⟩
  cases out with
  | normal result =>
    obtain ⟨value,completed⟩ := result
    cases completed <;> cases done
    exact step
  | typeError | throwValue => cases done

inductive PrivateValues (h : Store) (owner receiver : ObjectId) :
    List String → List Datum → Prop
  | nil : PrivateValues h owner receiver [] []
  | cons : findSlot h ⟨receiver,owner,label⟩ = some (.field v) →
      PrivateValues h owner receiver labels vs →
      PrivateValues h owner receiver (label :: labels) (v :: vs)

def gather (h : Store) (owner receiver : ObjectId) : List String → Option (List Datum)
  | [] => some []
  | name :: rest => do
    let .field v ← findSlot h ⟨receiver,owner,name⟩ | none
    return v :: (← gather h owner receiver rest)

theorem gather_iff {h owner receiver labels vs} :
    gather h owner receiver labels = some vs ↔ PrivateValues h owner receiver labels vs := by
  induction labels generalizing vs with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro ok; cases ok; rfl
  | cons name labels ih =>
    constructor
    · intro ok
      rw [gather] at ok
      obtain ⟨slot,found,done⟩ := splitBind ok
      cases slot with
      | field v =>
        obtain ⟨tail,read,done⟩ := splitBind done
        cases done
        exact .cons found (ih.mp read)
      | method | getter | setter | accessor => cases done
    · intro ok
      cases ok with
      | cons found more =>
        rw [gather,found]
        rename_i v tail
        change (do return v :: (← gather h owner receiver labels)) = _
        rw [ih.mpr more]
        rfl

def vectorBody (first : String) : Body := {result := .read .self first}

def arrayCall (h : Store) (receiver : ObjectId) (name first : String) (rest : List String) :
    Option (List Datum × Store) := do
  let id ← publicMethod h receiver name
  let code ← lookup id h.extra.functions
  if code.body = vectorBody first then
    let (.normal v,next) ← applyCode 1 id receiver .undef h | none
    let others ← gather next code.owner receiver rest
    return (v :: others,next)
  else none

theorem array_result {h : Store} {receiver owner id : ObjectId} {name first rest values}
    (found : publicMethod h receiver name = some id)
    (code : lookup id h.extra.functions = some ⟨owner,vectorBody first⟩)
    (fields : PrivateValues h owner receiver (first :: rest) values) :
    arrayCall h receiver name first rest = some (values,h) := by
  cases fields with
  | cons slot tail =>
    rename_i v vs
    have ran : applyCode 1 id receiver .undef h = some (.normal v,h) := by
      rw [lexical_receiver 0 h id receiver .undef _ code]
      change Classes.privateRead (applyCode 0) h ⟨receiver,owner,first⟩ = _
      rw [Classes.privateRead,slot]
    rw [arrayCall,found]
    change (do
      let code ← lookup id h.extra.functions
      if code.body = vectorBody first then
        let (.normal value,next) ← applyCode 1 id receiver .undef h | none
        let others ← gather next code.owner receiver rest
        return (value :: others,next)
      else none) = _
    rw [code]
    change (if vectorBody first = vectorBody first then do
       let (.normal value,next) ← applyCode 1 id receiver .undef h | none
       let others ← gather next owner receiver rest
       return (value :: others,next)
      else none) = _
    rw [ite_eq_left rfl,ran]
    change (do let others ← gather h owner receiver rest; return (v :: others,h)) = _
    rw [gather_iff.mpr tail]
    rfl

end JsProof.Test262.Classes.Elements
