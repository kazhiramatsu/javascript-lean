import Test262SmClassNamesProtected

/-!
Accessor definitions issue partial requests. Each closure receives the original receiver, with one argument for the setter and none for the getter. Retain earlier callable identities and verify replacement of each endpoint independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmMethodLiteral (Slice Command expectation GeneratedCheck)
open SmStrictRebind (less)
open SmMethodLiteral.Generated (name label stem)

namespace Access
open Protected (target)
open SmMethodLiteral (Form)
open Objects.Properties (applyOne Applies)

structure Entry where
  field : Key
  title : String
  argument : Option V
  effect : Objects.Completion V

def Entry.kind (e : Entry) : Form := if e.argument.isSome then .setter else .getter
def Entry.function (e : Entry) := fn 1 (e.kind.title e.title) (if e.argument.isSome then 1 else 0)
abbrev Registry := List (Nat × Entry)

def lookup (id : Nat) : Registry → Option Entry
  | [] => none
  | (i,e)::rest => if id = i then some e else lookup id rest

def invoke (registry : Registry) : Calls Unit := fun id self xs h =>
  match lookup id registry with
  | none => Protected.trap id self xs h
  | some e =>
    if self = .object target ∧ xs = e.argument.toList then (e.effect,h) else (.typeError,h)

def put (h : Store) (i : Nat) (k : Key) (fields : Properties.Fields) : Option Store := do
  let (.normal out,t) ← applyOne .object h i k fields | none
  guard (HarnessSelf.equal out (.object i))
  pure t

theorem put_iff {h i k fields t} :
    put h i k fields = some t ↔ Applies .object h i k fields (.normal (.object i),t) := by
  constructor
  · intro ok
    obtain ⟨⟨out,u⟩,hit,more⟩ := unpack ok
    cases out with
    | normal v =>
      obtain ⟨_,same,done⟩ := unpack more
      have e := (HarnessSelf.same_iff _ _).mp (guarded same)
      cases e
      cases done
      exact Objects.Properties.applyOne_iff.mp hit
    | _ => cases more
  · intro ok
    exact repack (Objects.Properties.applyOne_iff.mpr ok)
      (repack (held ((HarnessSelf.same_iff _ _).mpr rfl)) rfl)

def build (h : Store) (r : Registry) : List Entry → Option (Store × Registry)
  | [] => some (h,r)
  | e::es => do
    let (i,t) := h.allocate e.function
    let u ← put t target e.field (e.kind.request i)
    build u ((i,e)::r) es

inductive Built : Store → Registry → List Entry → Store → Registry → Prop
  | done : Built h r [] h r
  | push : h.node h.nodes.length = none →
      (h.allocate e.function).2.node h.nodes.length = some e.function →
      Applies .object (h.allocate e.function).2 target e.field (e.kind.request h.nodes.length)
        (.normal (.object target),u) →
      Built u ((h.nodes.length,e)::r) es t q → Built h r (e::es) t q

theorem built_iff {h r es t q} : build h r es = some (t,q) ↔ Built h r es t q := by
  constructor
  · induction es generalizing h r with
    | nil => intro ok;cases ok;exact .done
    | cons e es ih =>
      intro ok
      obtain ⟨_,step,tail⟩ := unpack ok
      exact .push (h.allocate_fresh e.function) (h.node_allocate e.function) (put_iff.mp step) (ih tail)
  · intro ok
    induction ok with
    | done => rfl
    | push _ _ step _ ih => exact repack (put_iff.mpr step) ih

def getter (k : Key) (title : String) (n : Nat) : Entry := ⟨k,title,none,.normal (num n)⟩
def setter (k : Key) (title : String) (v n : Nat) : Entry :=
  ⟨k,title,some (num v),.throwValue (num n)⟩

def session (es : List Entry) := (build Protected.empty [] es).getD (Protected.empty,[])

def Checked (es : List Entry) (k : Key) (i j result arg thrown : Nat) :=
  let h := (session es).1
  let r := (session es).2
  Built Protected.empty [] es h r ∧
  (h.node target).bind (fun o : Object => o.own k) = some (Objects.Descriptor.accessor (some i) (some j) true true) ∧
  Get (invoke r) h target k (.object target) 3 (.normal (num result),h) ∧
  Set (invoke r) h target k (num arg) (.object target) 3 (.throwValue (num thrown),h)

def keyA := key "hey"
def single := [getter keyA "hey" 3,setter keyA "hey" 5 2]
def cell := Symbols.Cell.localId 1 (some (ascii "hey"))
def earlier := (SmMethodLiteral.registered (ascii "1") (ascii "2")).2
def sym := (Symbols.reserve cell earlier).1
def keyB := Key.symbol sym
def repeated := [getter keyB "[hey]" 3,setter keyB "[hey]" 7 2,
    setter keyB "[hey]" 7 4,getter keyB "[hey]" 5]

theorem initial : Checked single keyA 9 10 3 5 2 :=
  ⟨built_iff.mp rfl,rfl,get_iff.mpr rfl,set_iff.mpr rfl⟩

theorem overwritten : Checked repeated keyB 12 11 5 7 4 :=
  ⟨built_iff.mp rfl,rfl,get_iff.mpr rfl,set_iff.mpr rfl⟩

end Access

end JsProof.Test262.SmClassNames
