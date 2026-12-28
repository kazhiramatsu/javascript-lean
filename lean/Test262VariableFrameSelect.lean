import Test262VariableFrameInit

/-!
Duplicate var declarations share one preinitialized global property. Only the selected branch instantiates an ordinary anonymous function. VariableDeclaration NamedEvaluation supplies __func. Invocation reads the captured global binding from its current owner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableFrame
open GeneratorMeta (key num str functionProto World unpack repack)
open LexicalDynamic (put)
open VariableHoist (allocate)
open Objects (Object)
open Values (Text)

structure Selection where
  there : Text
  here : Text
  test : Bool
  deriving Lean.ToExpr

def slots := allocate false [key "THERE",key "HERE",key "__func",key "__func"]

def begin (p : Selection) : Option Object := do
  let g ← put slots (key "THERE") (stringValue p.there)
  put g (key "HERE") (stringValue p.here)

def named (p : Selection) (v : V) : Object :=
  {properties := [(key "THERE",slot p.there),(key "HERE",slot p.here),
                   (key "__func",.data v true true false)]}

theorem duplicate_instantiated_once (p) : begin p = some (named p .undef) := rfl

structure Closure where
  created : Nat
  store : World
  free : String

def allocateFunction (free : String) : Closure :=
  let ready : World := {helpers := .plain}
  let (id,w) := ready.ordinary "__func"
  ⟨id,w,free⟩

def choose (b : Bool) : Closure :=
  if b then allocateFunction "HERE" else allocateFunction "THERE"

def identifier := (allocateFunction "HERE").created

theorem metadata (b) :
    let c := choose b
    c.created = identifier ∧
    c.store.role c.created = .ordinary ∧
    ∃ o, c.store.heap.node c.created = some o ∧ o.prototype = some functionProto ∧
      o.own (key "name") = some (.data (str "__func") false false true) ∧
      o.own (key "length") = some (.data (num 0) false false true) := by
  cases b <;> exact ⟨rfl,rfl,_,rfl,rfl,rfl,rfl⟩

def invoke (f : Closure) (g : Object) : Option V := do
  let .object id ← lookup g "__func" | none
  guard (id = f.created)
  let .ordinary := f.store.role id | none
  lookup g f.free

theorem captured (b g) (h : lookup g "__func" = some (.object identifier)) :
    invoke (choose b) g = lookup g (if b then "HERE" else "THERE") := by
  rw [invoke,h]
  cases b <;> rfl

def installed (p : Selection) := named p (.object identifier)

theorem selected (p) :
    invoke (choose p.test) (installed p) =
      some (stringValue (if p.test then p.here else p.there)) := by
  rw [captured _ _ rfl]
  cases p.test <;> rfl

def runSelection (p : Selection) : Option Object := do
  let g ← begin p
  guard ((← lookup g "__func") = .undef)
  let f := choose p.test
  let t ← put g (key "__func") (.object f.created)
  let got ← invoke f t
  guard (got = (← lookup t "HERE"))
  pure t

theorem selection_iff {p g} : runSelection p = some g ↔
    (if p.test then p.here else p.there) = p.here ∧ g = installed p := by
  have store : put (named p .undef) (key "__func") (.object (choose p.test).created) =
      some (installed p) := by cases p.test <;> rfl
  constructor
  · intro ok
    obtain ⟨_,ready,ok⟩ := unpack ok
    rw [duplicate_instantiated_once] at ready
    cases ready
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨_,hit,ok⟩ := unpack ok
    rw [store] at hit
    cases hit
    obtain ⟨_,read,ok⟩ := unpack ok
    rw [selected] at read
    cases read
    obtain ⟨_,found,ok⟩ := unpack ok
    have here : lookup (installed p) "HERE" = some (stringValue p.here) := rfl
    rw [here] at found
    cases found
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    exact ⟨Values.Datum.text.inj (Objects.Value.primitive.inj (ScopeEval.allowed same)),rfl⟩
  · rintro ⟨same,rfl⟩
    refine repack (duplicate_instantiated_once p) (repack (x := Objects.Value.undef) rfl
      (repack (x := ()) rfl (repack store (repack (selected p)
        (repack (x := stringValue p.here) rfl (repack (x := ()) ?_ rfl))))))
    rw [same,guard,ite_eq_left rfl];rfl

end JsProof.Test262.VariableFrame
