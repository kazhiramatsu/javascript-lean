import Test262AnnexLocalArguments

/-!
Edition 16 B.3.2.4 through B.3.2.6 allow two sloppy function declarations in one block or case block. Replacing either with a var conflicts with the other declaration, so there is no outer alias. The last instantiated function overwrites the shared mutable lexical cell even when no case is chosen. In a different Script a published Annex B alias conflicts with a later global lexical declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLocal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open LexicalInit (Store reserve install initialized)

open AnnexRealm (initial name functionValue block)

inductive Decl where | function | lexical | variableStatement

def wellDeclared (strict : Bool) : Decl → Decl → Bool
  | .function,.function => !strict
  | .variableStatement,.variableStatement => true
  | _,_ => false

theorem duplicate_rule :
    wellDeclared false .function .function = true ∧
    wellDeclared true .function .function = false ∧
    wellDeclared false .lexical .function = false ∧
    wellDeclared false .variableStatement .function = false ∧
    wellDeclared false .function .variableStatement = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def repeated (i : Nat) (a b : V) (s : Store) : Option Store := do
  let init ← install i a (reserve i false s)
  match LexicalInit.lookup i init with
  | some ⟨_,.initialized _⟩ => assign i b init
  | _ => none

theorem last (i a b s) :
    ∃ t, repeated i a b s = some t ∧ cell i t = some b ∧
      ∀ j, j ≠ i → LexicalInit.lookup j t = LexicalInit.lookup j s := by
  let before := reserve i false s
  let first := initialized i false a before
  refine ⟨initialized i false b first,?_,(assigned i a b first).2,?_⟩
  · rw [repeated,(LexicalInit.once i false a b s).1]
    change (match LexicalInit.lookup i (initialized i false a before) with
      | some ⟨_,.initialized _⟩ => assign i b (initialized i false a before)
      | _ => none) = _
    rw [LexicalInit.own]
    exact (assigned i a b before).1
  · intro j diff
    exact (LexicalInit.other diff _ first).trans
      ((LexicalInit.other diff _ before).trans (LexicalInit.other diff _ s))

def doubleBlock (selection : Bool) (s : State) : Option State := do
  guard (wellDeclared false .function .function)
  let lexical ← if selection then install 1 .undef (reserve 1 false []) else some []
  let (a,s) := named s "a"
  let (b,s) := named s "a"
  let inner ← repeated 0 (.object a) (.object b) lexical
  if selection then
    let x ← cell 1 inner
    guard (GeneratorMeta.strict x (num 1) = false)
    guard (GeneratorMeta.strict x (num 2) = false)
  guard (wellDeclared false .variableStatement .function = false)
  guard (wellDeclared false .function .variableStatement = false)
  pure s

theorem no_alias (selection : Bool) (s : State) :
    let first := named s "a"
    let next := named first.2 "a"
    doubleBlock selection s = some next.2 ∧
    next.2.globals = s.globals ∧ next.2.locals = s.locals ∧ first.1 < next.1 := by
  dsimp only
  refine ⟨?_,rfl,rfl,?_⟩
  · cases selection <;> rfl
  · dsimp only [named,GeneratorMeta.World.ordinary,GeneratorMeta.World.fresh,Objects.Heap.allocate]
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)

structure Record where
  object : Objects.Object
  vars : List Objects.Key

def publish : Option Record := do
  let before ← LexicalDynamic.declare initial.visible name false
  let g ← AnnexEval.overwrite before "test262Fn" (← block)
  pure ⟨g,[name]⟩

def lasting : Record :=
  ⟨initial.visible.put name (.data functionValue true true false),[name]⟩

inductive Rejection where
  | syntax | reference
  deriving DecidableEq

/-- The first lexical conflict stops GlobalDeclarationInstantiation
before the var declarations are installed. -/
def nextScript (s : Record) : Option (Option Rejection × Record) := do
  if name ∈ s.vars then pure (some .syntax,s)
  else if AnnexRealm.restricted s.object then pure (some .syntax,s)
  else none

def unresolved (s : Record) : Option Rejection := do
  let none := s.object.own (key "x") | none
  let proto ← GeneratorMeta.intrinsicHeap.node GeneratorMeta.objectProto
  let none := proto.own (key "x") | none
  pure .reference

def conflict : Option (List Rejection) := do
  let s ← publish
  let (some e,t) ← nextScript s | none
  pure [e,← unresolved t]

theorem unchanged {s : Record} (blocked : name ∈ s.vars) :
    nextScript s = some (some .syntax,s) := by
  rw [nextScript,ite_eq_left blocked];rfl

theorem stopped :
    publish = some lasting ∧ name ∈ lasting.vars ∧
    AnnexRealm.restricted lasting.object = true ∧
    nextScript lasting = some (some .syntax,lasting) ∧
    lasting.object.own (key "x") = none ∧
    unresolved lasting = some .reference ∧
    conflict = some [.syntax,.reference] :=
  ⟨rfl,.head _,rfl,unchanged (.head _),rfl,rfl,rfl⟩

end JsProof.Test262.AnnexLocal
