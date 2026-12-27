import Test262SuperPoisonRealm

/-!
Both super property paths start at the same home object's internal
prototype. The toString invocation passes the home receiver and includes
a real @@toStringTag read before selecting the built-in tag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperPoison
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout declare)
open CompoundAccess (constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

def first (annex : LayoutMode) := (ready annex).nodes.length
def second (annex : LayoutMode) := first annex + 1
def home (annex : LayoutMode) := first annex + 2

def methods (annex : LayoutMode) : World :=
  let h := ((ready annex).allocate (ObjectBox.functionObject 0)).2
  let t := (h.allocate (ObjectBox.functionObject 0)).2
  let o : Object := {prototype := some root}
  let obj := (o.put (key "superExpression") (.fresh (.object (first annex)))).put
    (key "superIdentifierName") (.fresh (.object (second annex)))
  (t.allocate obj).2

def tagging (msg : Text) : Tagging.Operations State where
  realm := ObjectBox.realm
  brands := {
    array := fun h i => h.extra.arrays.contains i || i == Brand.array.prototype
    proxy := fun _ _ => .ordinary }
  slots _ _ := {}
  get h i k v := get (calls msg) h i k v h.nodes.length

def invoke (msg : Text) (h : World) (fn self : V) : Option (Outcome State V) := do
  guard (decide (fn = .object tagMethod))
  Tagging.run (tagging msg) h self

def expression (annex : LayoutMode) (msg source : Text) :=
  SuperRef.evaluate (ops msg) (home annex) (constant (.object (home annex)))
    (constant (.primitive (.text (lower source)))) (methods annex)

def identifier (annex : LayoutMode) (msg : Text) :=
  SuperRef.call (ops msg) (home annex) (constant (.object (home annex)))
    (constant (str "toString")) (invoke msg) (methods annex)

def linked (annex : LayoutMode) :=
  ObjectBox.read (methods annex) (home annex) (key "superExpression") = some (.object (first annex)) ∧
  ObjectBox.read (methods annex) (home annex) (key "superIdentifierName") = some (.object (second annex))

theorem methods_installed (annex : LayoutMode) : linked annex := by
  rcases annex with ⟨legacy,side⟩; cases legacy <;> cases side <;> exact ⟨rfl,rfl⟩

theorem inherited_constructor (annex : LayoutMode) (msg : Text) {source : Text}
    (correct : lower source = GeneratorMeta.ascii "constructor") :
    expression annex msg source = some (.normal (.object Brand.ordinary.ctor),methods annex) := by
  rw [expression,correct]
  rcases annex with ⟨legacy,side⟩; cases legacy <;> cases side <;> rfl

theorem described (annex : LayoutMode) (msg : Text) :
    identifier annex msg = some (.normal (str "[object Object]"),methods annex) ∧
    Tagging.Describes (tagging msg) (methods annex) (.object (home annex))
      (.normal (str "[object Object]"),methods annex) := by
  rcases annex with ⟨legacy,side⟩; cases legacy <;> cases side <;> exact ⟨rfl,Tagging.sound rfl⟩

def methodTest (annex : LayoutMode) (msg source : Text) (expected : Brand) (tag : Text) :
    Option World := do
  guard (source.all (· < 128))
  guard (decide (lower source = GeneratorMeta.ascii "constructor"))
  let (.normal ctor,_) ← expression annex msg source | none
  guard (decide (ctor = .object expected.ctor))
  let (.normal text,t) ← identifier annex msg | none
  guard (decide (text = .primitive (.text tag)))
  return t

def MethodPass (annex : LayoutMode) (msg source : Text) (expected : Brand) (tag : Text) (w : World) :=
  linked annex ∧ source.all (· < 128) = true ∧ lower source = GeneratorMeta.ascii "constructor" ∧
    expression annex msg source = some (.normal (.object expected.ctor),methods annex) ∧
    identifier annex msg = some (.normal (.primitive (.text tag)),w) ∧
    Tagging.Describes (tagging msg) (methods annex) (.object (home annex))
      (.normal (.primitive (.text tag)),w)

theorem method_iff {annex : LayoutMode} {msg source : Text} {expected : Brand} {tag : Text} {w : World} :
    methodTest annex msg source expected tag = some w ↔ MethodPass annex msg source expected tag w := by
  constructor
  · intro ok
    unfold methodTest at ok
    obtain ⟨_,ascii,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    have name := of_decide_eq_true (guarded valid)
    have expr := inherited_constructor annex msg name
    have tagRead := described annex msg
    rw [expr] at ok
    dsimp only [Bind.bind,Option.bind] at ok
    rw [tagRead.1] at ok
    dsimp only at ok
    obtain ⟨_,ctor,ok⟩ := unpack ok
    obtain ⟨_,text,done⟩ := unpack ok
    cases done
    have same := of_decide_eq_true (guarded text)
    rw [of_decide_eq_true (guarded ctor)] at expr
    refine ⟨methods_installed _,guarded ascii,name,expr,?_,?_⟩
    · rw [← same];exact tagRead.1
    · rw [← same];exact tagRead.2
  · rintro ⟨_,ascii,name,expr,observed,_⟩
    rw [methodTest,ascii,decide_eq_true name,expr]
    dsimp only [guard,ite_true,Bind.bind,Option.bind]
    rw [decide_eq_true (Eq.refl (Objects.Value.object expected.ctor)),observed]
    dsimp only
    rw [decide_eq_true (Eq.refl (Objects.Value.primitive (.text tag)))];rfl
end JsProof.Test262.SuperPoison
