import Test262SmClassHeritageRead

/-!
Three different heritage failures. Math.sin has no [[Construct]] so it short-circuits prototype access. A primitive string fails immediately. An ordinary constructor with a replaced prototype must be read before failure. Extends null follows its own successful branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassHeritage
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
open SmClassPrototype (Loop loop loop_iff)

open ClassDefinition (Selected)
def global : Nat := 8
def mathId : Nat := 9
def sinId : Nat := 10
def nope : Nat := 12
def scope : Object :=
  {prototype:=some 0,properties:=[(key "Math",.data (.object mathId) true false true),
    (key "baseMethodCalled",.data .undef true true false),
    (key "staticMethodCalled",.data .undef true true false),
    (key "overrideCalled",.data .undef true true false),
    (key "nope",.data (.object nope) true true false)]}
def math : Object :=
  {prototype:=some 0,properties:=[(key "sin",.data (.object sinId) true false true)]}
def prelude : Store :=
  ⟨SmSuperSpread.initial.nodes ++ [scope,math,fn 1 "sin" 1],()⟩
def initial := (FunctionNew.ordinary prelude "nope" 0).2

def gate (ctor : Bool) : ClassDefinition.Heritage Unit := ⟨1,fun _ => ctor,TargetSuper.inherited⟩

def Sine :=
  Indexed.read initial global (key "Math") = some (.object mathId) ∧
  Indexed.read initial mathId (key "sin") = some (.object sinId) ∧
  ∀ read : ClassDefinition.Reader Unit,
    Selected ⟨1,fun _ => false,read⟩ initial (.object sinId) (.typeError,initial)

theorem invalidSin : Sine := ⟨rfl,rfl,fun _ => .inl ⟨rfl,rfl⟩⟩

def noParent : ClassDefinition.Parent := ⟨1,none⟩

theorem nullSelected (h : Store) :
    Selected (gate false) h (.primitive .null) (.normal noParent,h) := rfl

theorem primitive (s : Text) (h : Store) :
    Selected (gate false) h (.primitive (.text s)) (.typeError,h) := rfl

def assign (h : Store) (i : Nat) (k : String) (v : V) : Option Store := do
  let (.normal _,t) ← SmSuperOnce.body (key k) v i h | none
  pure t

theorem assign_iff {h i k v t} :
    assign h i k v = some t ↔ SmSuperOnce.Write (key k) v h i t := by
  constructor
  · intro ok
    obtain ⟨_,write,done⟩ := unpack ok
    obtain ⟨_,effect,rfl⟩ := SmSuperOnce.body_iff.mp write
    cases done
    exact effect
  · intro ok
    exact repack (SmSuperOnce.body_iff.mpr ⟨_,ok,rfl⟩) rfl

def poison (s : Text) (h : Store) : Option Store := do
  let () ← verify h global "nope" (.object nope)
  let t ← assign h nope "prototype" (.primitive (.text s))
  let () ← verify t nope "prototype" (.primitive (.text s))
  pure t

structure Poisoned (s : Text) (h t : Store) : Prop where
  function : Indexed.read h global (key "nope") = some (.object nope)
  written : SmSuperOnce.Write (key "prototype") (.primitive (.text s)) h nope t
  read : Indexed.read t nope (key "prototype") = some (.primitive (.text s))

theorem poison_iff {s h t} : poison s h = some t ↔ Poisoned s h t := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,found,a⟩ := unpack ok
    obtain ⟨_,write,b⟩ := unpack a
    obtain ⟨⟨⟩,read,done⟩ := unpack b
    cases done
    exact ⟨verify_iff.mp found,assign_iff.mp write,verify_iff.mp read⟩
  · intro ok
    exact repack (verify_iff.mpr ok.function) (repack (assign_iff.mpr ok.written)
      (repack (verify_iff.mpr ok.read) rfl))

theorem Poisoned.reject {s h t} (ok : Poisoned s h t) :
    Get deny t nope (key "prototype") (.object nope) t.nodes.length
      (.normal (.primitive (.text s)),t) ∧
    Selected (gate true) t (.object nope) (.typeError,t) :=
  ⟨Indexed.get_data ok.read deny,.inr ⟨rfl,
    .normal (get_iff.mp (Indexed.get_data ok.read deny)) rfl⟩⟩

def parentValue (h : Store) (base : Nat) : Parent → Option V
  | .object => Indexed.read h 2 (key "prototype")
  | .function => Indexed.read h 3 (key "prototype")
  | .nullLiteral => some (.primitive .null)
  | .base => some (.object base)
  | .basePrototype => Indexed.read h base (key "prototype")

def checkLink (h : Store) (i p : Nat) (expected : Parent) : Option Unit := do
  let (.normal v,_) ← Lineage.direct h i | none
  let w ← parentValue h p expected
  guard (HarnessSelf.equal v w)

def Link (h : Store) (i p : Nat) (expected : Parent) :=
  ∃ o, h.node i = some o ∧ parentValue h p expected = some (Prototypes.encode o.prototype)

theorem checkLink_iff {h i p expected} :
    checkLink h i p expected = some () ↔ Link h i p expected := by
  constructor
  · intro ok
    obtain ⟨out,direct,more⟩ := unpack ok
    obtain ⟨o,node,rfl⟩ := Lineage.direct_iff.mp direct
    obtain ⟨_,value,ok⟩ := unpack more
    cases (HarnessSelf.same_iff _ _).mp (guarded ok)
    exact ⟨o,node,value⟩
  · rintro ⟨o,node,hit⟩
    exact repack (Lineage.direct_iff.mpr ⟨o,node,rfl⟩)
      (repack hit (held ((HarnessSelf.same_iff _ _).mpr rfl)))

theorem Link.observed {h i p expected} (ok : Link h i p expected)
    (r : Boxing.Realm Unit) :
    ∃ v, Lineage.objectGet r h (.object i) = some (.normal v,h) ∧ parentValue h p expected = some v := by
  obtain ⟨o,node,hit⟩ := ok
  exact ⟨_,Lineage.direct_iff.mpr ⟨o,node,rfl⟩,hit⟩

def measure (pair : Pair) (p : Nat) (h : Store) (i : Nat) : Option Store := do
  let () ← checkLink h i p pair.constructor
  let () ← verify h i "prototype" (.object (i-1))
  let () ← checkLink h (i-1) p pair.prototype
  pure h

structure Measured (pair : Pair) (p : Nat) (h : Store) (i : Nat) (t : Store) : Prop where
  ctor : Link h i p pair.constructor
  field : Indexed.read h i (key "prototype") = some (.object (i-1))
  proto : Link h (i-1) p pair.prototype
  same : t = h

theorem measure_iff {g p h i t} : measure g p h i = some t ↔ Measured g p h i t := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,a,ok⟩ := unpack ok
    obtain ⟨⟨⟩,b,ok⟩ := unpack ok
    obtain ⟨⟨⟩,c,done⟩ := unpack ok
    cases done
    exact ⟨checkLink_iff.mp a,verify_iff.mp b,checkLink_iff.mp c,rfl⟩
  · rintro ⟨a,b,c,rfl⟩
    exact repack (checkLink_iff.mpr a) (repack (verify_iff.mpr b)
      (repack (checkLink_iff.mpr c) rfl))

end JsProof.Test262.SmClassHeritage
