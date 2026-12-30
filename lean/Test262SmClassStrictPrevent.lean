import Test262SmClassStrictRead
import Test262SmSuperAbsentCatch
import ObjectAssignmentProperty
import ObjectClosedDefinition

/-!
An ordinary empty literal is allocated and closed. The subsequent property search reaches Object.prototype and misses. The receiver remains non-extensible, so assignment in strict code throws and assignment in loose code yields the RHS. The argument-less case returns undefined, causing a later assignment error in either mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassStrict
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff)

open SmSuperAccess (hooks constant)
open SmSuperAbsent (Caught caught after)


def ctorObject := fn 1 "Object" 1 [link 0 false,hidden "preventExtensions" (.object 11) true]
def start := ((SmSuperAbsent.start.setNode 2 ctorObject).allocate (fn 1 "preventExtensions" 1)).2

structure Ready (h : Store) : Prop where
  root : h.node 0 = some FunctionNew.root
  obj : h.node 2 = some ctorObject
  error : h.node 8 = some SmSuperAbsent.proto
  fn : h.node 11 = some (GeneratorMeta.fn 1 "preventExtensions" 1)

theorem initial : Ready start := ⟨rfl,rfl,rfl,rfl⟩

def Keeps (h t : Store) := ∀ i o, h.node i = some o → t.node i = some o

theorem Ready.kept {h t} (ok : Ready h) (old : Keeps h t) : Ready t :=
  ⟨old _ _ ok.root,old _ _ ok.obj,old _ _ ok.error,old _ _ ok.fn⟩

theorem Ready.fresh {h} (ok : Ready h) (o : Object) : Ready (h.allocate o).2 :=
  ok.kept fun _ _ e => Heap.allocate_preserves e o

theorem Ready.method {h} (ok : Ready h) :
    Get deny h 2 (key "preventExtensions") (.object 2) h.nodes.length (.normal (.object 11),h) :=
  ⟨_,(Search.own (n:=0) ok.obj rfl).mono (Nat.le_trans (Nat.succ_pos _) (Heap.node_lt ok.obj)),.data⟩

def literal : Object := {prototype:=some 0}

def locked (h : Store) := (h.allocate literal).2.setNode h.nodes.length (Integrity.close literal)

theorem locked_preserves (h : Store) : Keeps h (locked h) := by
  intro i o hit
  unfold locked
  rw [Heap.node_setNode_other _ (Nat.ne_of_lt (Heap.node_lt hit))]
  exact Heap.allocate_preserves hit _

theorem locked_node (h : Store) :
    (locked h).node h.nodes.length = some (Integrity.close literal) :=
  Heap.node_setNode (h.node_allocate _) _

def prevent (arg : Bool) (h : Store) : Option (Outcome Unit V) := do
  let (.normal (.object 11),t) ← Objects.get deny h 2 (key "preventExtensions") (.object 2)
    h.nodes.length | none
  if arg then
    let (i,s) := t.allocate literal
    Integrity.Mutation.run Integrity.ordinary s i .prevent
  else pure (.normal .undef,t)

theorem with_object {h} (ok : Ready h) :
    prevent true h = some (.normal (.object h.nodes.length),locked h) :=
  repack (get_iff.mp ok.method) (Objects.Properties.ClosedDefinition.prevent (h.node_allocate literal))

theorem no_object {h} (ok : Ready h) : prevent false h = some (.normal .undef,h) :=
  repack (get_iff.mp ok.method) rfl

def assignment (strict arg : Bool) (v : V) := Assignment.Property.actions hooks strict
    (prevent arg) (constant (str "prop")) (constant v)

theorem blocked {h} (ok : Ready h) (v : V) :
    let t := locked h
    Objects.Set deny t h.nodes.length (key "prop") v (.object h.nodes.length)
      t.nodes.length (.normal false,t) := by
  let t := locked h
  have fresh := locked_node h
  have ready : Ready t := ok.kept (locked_preserves h)
  have search : Search t h.nodes.length (key "prop") 2 none :=
    .parent fresh rfl rfl (.missing ready.root rfl rfl)
  exact ⟨none,search.mono (Nat.le_trans (by decide : 2 ≤ 3) (Heap.node_lt ready.obj)),
    .absent (.closed fresh rfl rfl)⟩

theorem strict_write {h} (ok : Ready h) (v : V) :
    Assignment.Executes (assignment true true v) h (.typeError,locked h) := by
  apply Assignment.run_iff.mp
  apply Assignment.write_failed (r:=((.object h.nodes.length : V),str "prop"))
    (t:=locked h) (u:=locked h) (v:=v) _ rfl
  · change Assignment.Property.write hooks true (locked h) (.object h.nodes.length,str "prop")
      v = some (.typeError,locked h)
    apply Assignment.Property.write_iff.mpr
    exact .normal rfl (.normal rfl ⟨_,blocked ok v,rfl⟩)
  · exact Objects.Compound.Property.resolve_iff.mpr (.normal (with_object ok) (.normal rfl rfl))

theorem sloppy_write {h} (ok : Ready h) (v : V) :
    Assignment.Executes (assignment false true v) h (.normal v,locked h) := by
  exact Assignment.Property.success.mpr ⟨_,_,_,_,_,with_object ok,rfl,rfl,
    .normal rfl (.normal rfl ⟨_,blocked ok v,rfl⟩)⟩

theorem missing_write {h} (ok : Ready h) (strict : Bool) (v : V) :
    Assignment.Executes (assignment strict false v) h (.typeError,h) :=
  Assignment.run_iff.mp (Assignment.Property.null_after_rhs (no_object ok) rfl rfl (.inl rfl))

end JsProof.Test262.SmClassStrict
