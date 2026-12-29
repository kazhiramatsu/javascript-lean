import Test262ReferenceUpdatePosition

/-!
A real ObjectDefineProperties collection and write precedes both typeof operands. The getter on the global object performs a count++ with the same update semantics. Only the successful getter call with the designated receiver and zero arguments is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceUpdate
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects
open Objects.Compound
open WithEval (globalScope)
open AnnexProperty (allowed permit)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open Objects.Update (Position Operation)
open Compound.ArithmeticNumber (sum)

namespace Getter

def ctor := fn 3 "Object" 1 [link 1 false,hidden "defineProperties" (.object 4) true]

def initial : World :=
  (((start ["count"]).setNode 2 ctor).allocate (fn 3 "defineProperties" 2)).2

def descriptor (name : String) (v : V) : Object :=
  {ordinary with properties := [(key name,.fresh v)]}

def bag (x y : Nat) : Object :=
  {ordinary with properties := [(key "x",.fresh (.object x)),(key "y",.fresh (.object y))]}

def argument (h : World) :=
  let (i,s) := h.allocate ordinary
  let (x,t) := s.allocate (descriptor "value" (num 1))
  let (y,u) := t.allocate ordinary
  let (g,w) := u.allocate (fn 3 "get" 0)
  (i,(w.setNode y (descriptor "get" (.object g))).setNode i (bag x y))

def hooks : Objects.Properties.Hooks Unit where
  call := (context "" false).calls
  callable h id := decide (id = 8 ∧ h.node 8 = some (fn 3 "get" 0))

def apply (strict : Bool) : Option World := do
  let h ← put "count" (constant (num 0)) initial strict
  let (.object 2,s) ← read "Object" strict h | none
  let (.normal (.object 4),s) ← Objects.get hooks.call s 2 (key "defineProperties")
    (.object 2) s.nodes.length | none
  let (i,s) := argument s
  let (.normal (.object 0),t) ← Objects.Properties.defineProperties hooks s s.nodes.length 0 i | none
  pure t

theorem first : sum (.ofNat 0) (.ofNat 1) = some (.ofNat 1) := by decide +kernel

def quick (x y : Values.Number) :=
  if x = .ofNat 0 ∧ y = .ofNat 1 then some (.ofNat 1) else sum x y

theorem quick_eq (x y) : quick x y = sum x y := by
  rw [quick]
  split
  · rename_i same
    obtain ⟨rfl,rfl⟩ := same
    exact first.symm
  · rfl

theorem adjust_eq (v : V) :
    Objects.Update.adjust quick .inc v = Objects.Update.adjust sum .inc v := by
  cases v with
  | primitive p => cases p <;> first | rfl | simp only [Objects.Update.adjust,quick_eq]
  | _ => rfl

def counter (strict : Bool) := {lexical strict "count" with sum := quick}

theorem exact_counter {strict h t v}
    (ok : Objects.Update.run (counter strict) (op .after) h = some (.normal v,t)) :
    Objects.Update.Executes (lexical strict "count") (op .after) h (.normal v,t) := by
  obtain ⟨i,a,r,y,b,old,s,next,lhs,right,cast,adjust,write,eq⟩ :=
    Objects.Update.normal_iff.mp (Objects.Update.run_iff.mp ok)
  refine Objects.Update.normal_iff.mpr ⟨i,a,r,y,b,old,s,next,lhs,right,cast,?_,write,eq⟩
  exact (adjust_eq old).symm.trans adjust

def call (strict : Bool) (id : ObjectId) (receiver : V) (args : List V) (h : World) :
    Option (Outcome Unit V) :=
  match id,receiver,args with
  | 8,.object 0,[] =>
    (Objects.Update.run (counter strict) (op .after) h).map
      (Outcome.map fun _ => num 1)
  | _,_,_ => none

-- The total hook is used only at a successful Get below. The sentinel
-- cannot yield a value through WithEval.fetch.
def invoke (strict : Bool) : Calls Unit := fun id receiver args h =>
  (call strict id receiver args h).getD (.throwValue .undef,h)

def valueOf (strict : Bool) (x : String) (h : World) :=
  let c := {context x strict with calls := invoke strict}
  WithEval.fetch c [globalScope] globalScope h

def observe (strict : Bool) (x : String) (h : World) : Option (Text × World) := do
  let (.primitive (.number _),t) ← valueOf strict x h | none
  pure (ascii "number",t)

def xProp := Descriptor.data (num 1) false false false
def yProp := Descriptor.accessor (some 8) none false false

def prepared : World :=
  (argument (initial.setNode 0 (global.put (key "count") (cell (num 0))))).2

def stored (n : Nat) : World :=
  prepared.setNode 0 (((global.put (key "count") (cell (num n))).put (key "x") xProp).put
    (key "y") yProp)

theorem defines : Objects.Properties.DefinesMany hooks prepared prepared.nodes.length 0 5
    (.normal (.object 0),stored 0) := Objects.Properties.defineProperties_iff.mp rfl

theorem descriptors (strict : Bool) :
    apply strict = some (stored 0) ∧ own (stored 0) "x" = some xProp ∧
    own (stored 0) "y" = some yProp := by
  cases strict <;> exact ⟨rfl,rfl,rfl⟩

theorem getter_effect {strict id receiver args h v t}
    (returned : invoke strict id receiver args h = (.normal v,t)) :
    id = 8 ∧ receiver = .object 0 ∧ args = [] ∧ v = num 1 ∧
    ∃ old, Objects.Update.Executes (lexical strict "count") (op .after) h (.normal old,t) := by
  unfold invoke at returned
  cases ran : call strict id receiver args h with
  | none => rw [ran] at returned; cases returned
  | some pair =>
    rw [ran] at returned
    change pair = _ at returned
    subst pair
    unfold call at ran
    split at ran
    · obtain ⟨⟨status,w⟩,step,eq⟩ := Assign.map_some ran
      cases status <;> cases eq
      exact ⟨rfl,rfl,rfl,rfl,_,exact_counter step⟩
    · cases ran

theorem once (strict : Bool) :
    valueOf strict "x" (stored 0) = some (num 1,stored 0) ∧
    invoke strict 8 (.object 0) [] (stored 0) = (.normal (num 1),stored 1) ∧
    valueOf strict "y" (stored 0) = some (num 1,stored 1) ∧
    read "count" strict (stored 1) = some (num 1,stored 1) := by
  cases strict <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Getter

end JsProof.Test262.ReferenceUpdate
