import Test262SmSuperBypassTags

/-!
A super reference bypasses own and intermediate overrides. An ordinary Set would refuse the inherited read-only property. Starting at the base does allow a fresh receiver property while preserving the read-only descriptor on the derived prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperBypass
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)

namespace Skip

def base := TargetSuper.fresh TargetSuper.origin "base" 0 start
def h0 := TargetSuper.proto (some 6) 9
def h1 := putMethod h0 "toString" 10
def h2 := putMethod h1 "testSkipGet" 11
def h3 := putMethod h2 "testSkipDerivedOverrides" 12
def h4 := putMethod h3 "testSkipSet" 13
def layout (o : Object) (xs : List Object) :=
  stack base ([o,TargetSuper.constructor "derived" 0 7 8] ++ xs)
def f1 := fn 1 "toString" 0
def f2 := fn 1 "testSkipGet" 0
def f3 := fn 1 "testSkipDerivedOverrides" 0
def f4 := fn 1 "testSkipSet" 0
def fields (p : Changes) : Properties.Fields := {writable:=some false,value:=some (text p.locked)}
def k := key "nonWritableProp"
def locked (p : Changes) := h4.put k (fields p).complete
def ready (p : Changes) := layout (locked p) [f1,f2,f3,f4]
def built (p : Changes) := enter (ready p) 8
def recv : V := .object 14
def prop (s : Text) := (receiver 8).put (key "prop") (.fresh (text s))
def first (p : Changes) := (built p).setNode 14 (prop p.initial)
def second (p : Changes) := (built p).setNode 14 (prop p.next)
def third (p : Changes) := (built p).setNode 14 ((prop p.next).put k (.fresh (text p.written)))

def regular (p : Changes) : Expression Unit := fun h =>
  Objects.Compound.chain (Objects.get deny h 14 (key "toString") recv 3) fun f t =>
    match f with
    | .object 10 => some (.throwValue (text p.poison),t)
    | _ => applyTag t f recv

def byCall (h : Store) : Option (Outcome Unit V) := do
  let (.normal (.object i),t) ← Objects.get deny h 2 (key "prototype") (.object 2) 1 | none
  let (.normal (.object f),u) ← Objects.get deny t i (key "toString") (.object i) 1 | none
  let (.normal (.object 5),w) ← Objects.get deny u f (key "call") (.object f) 2 | none
  applyTag w (.object f) recv

def op (name : String) (s : Text) :=
  SuperRef.assignment hooks true 8 (constant recv) (constant (str name)) (constant (text s))

structure Shape (p : Changes) : Prop where
  declared : SmSuperSpread.Defined 7 base "derived" 0 (layout h0 [])
  f1 : Creates (layout h0 []) 8 h0 "toString" 0 (layout h1 [Skip.f1])
  f2 : Creates (layout h1 [Skip.f1]) 8 h1 "testSkipGet" 0 (layout h2 [Skip.f1,Skip.f2])
  f3 : Creates (layout h2 [Skip.f1,Skip.f2]) 8 h2 "testSkipDerivedOverrides" 0
    (layout h3 [Skip.f1,Skip.f2,Skip.f3])
  f4 : Creates (layout h3 [Skip.f1,Skip.f2,Skip.f3]) 8 h3 "testSkipSet" 0
    (layout h4 [Skip.f1,Skip.f2,Skip.f3,Skip.f4])
  define : Properties.Applies .object (layout h4 [Skip.f1,Skip.f2,Skip.f3,Skip.f4]) 8 k (fields p)
    (.normal (.object 8),ready p)
  built : SmSuperHome.Constructed 7 9 (ready p) (Skip.built p)
  writes : Set deny (Skip.built p) 14 (key "prop") (text p.initial) recv 4 (.normal true,first p)
  get : Finds (first p) 14 "testSkipGet" 11 2
  visible : Get deny (first p) 14 (key "prop") recv 1 (.normal (text p.initial),first p)
  hidden : SuperRef.evaluate hooks 8 (constant recv) (constant (str "prop")) (first p) =
    some (.normal .undef,first p)
  override : Finds (first p) 14 "testSkipDerivedOverrides" 12 2
  poison : regular p (first p) = some (.throwValue (text p.poison),first p)
  tag : Tagged (first p) 8 14
  explicit : byCall (first p) = some (.normal SmSuperBypass.tag,first p)

theorem shape (p : Changes) : Shape p :=
  ⟨⟨rfl,rfl⟩,creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,
    creates rfl rfl rfl rfl,Properties.applyOne_iff.mp rfl,
    SmSuperHome.construct (name:="derived") (proto:=8) rfl rfl,set_iff.mpr rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,rfl,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl,Tagging.sound rfl,rfl,rfl,rfl⟩,rfl⟩

structure Writes (p : Changes) : Prop where
  select : Finds (first p) 14 "testSkipSet" 13 2
  overwrite : Assignment.Executes (op "prop" p.next) (first p) (.normal (text p.next),second p)
  saved : Get deny (second p) 14 (key "prop") recv 1 (.normal (text p.next),second p)
  inherited : Get deny (second p) 14 k recv 2 (.normal (text p.locked),second p)
  wouldFail : Set deny (second p) 14 k (text p.written) recv 2 (.normal false,second p)
  create : Assignment.Executes (op "nonWritableProp" p.written) (second p)
    (.normal (text p.written),third p)
  own : Get deny (third p) 14 k recv 1 (.normal (text p.written),third p)
  keeps : (third p).node 8 = some (locked p) ∧
    (locked p).own k = some (.data (text p.locked) false false false)

theorem writes (p : Changes) : Writes p :=
  ⟨get_iff.mpr rfl,Assignment.run_iff.mp rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    set_iff.mpr rfl,Assignment.run_iff.mp rfl,get_iff.mpr rfl,⟨rfl,rfl⟩⟩

end Skip

end JsProof.Test262.SmSuperBypass
