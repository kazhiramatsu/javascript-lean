import Test262IntlPluralPropertiesFields
import Test262IntlPluralMembersRealm
import ObjectIntlPrototypeTaintResolve

/-!
Construct two separate PluralRules instances and their distinct resolved records. Keep the first record in the heap while obtaining the second one. Class-probe state is a ghost extension of the same ordinary node list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralProperties
open Values Objects


open Objects.Intl
open ResultTable (Payload)
open PrototypeTaint (Default Matcher)
open IntlPluralMembers (frame allocated properInstance)
open IntlConstruction (calls proto initial Proper Selected proper)
open GeneratorMeta (V Store key)

def options (h : Store) := EmptyOptions.fresh h
def resolve (old : Slots) (h : Store) (i : ObjectId) (s : Text) (other : Payload) :=
  Intl.enter (register old i .plural) "PluralRules" (.object i) [] (options h)
    fun _ _ t => some (.normal (t.allocate (record s other)).1,(t.allocate (record s other)).2)

def result (h : Store) (s : Text) (other : Payload) := ((options h).allocate (record s other)).2
def first (s : Text) (left : Payload) := result allocated s left
def second (s : Text) (left : Payload) :=
  ((first s left).allocate (ConstructorRealm.instanceObject proto)).2
def after (s : Text) (left right : Payload) := result (second s left) s right
def asProbes (h : Store) : Classes.Store := ⟨h.nodes,{}⟩

theorem secondChosen (s left) : Selected .plural (first s left) :=
  ⟨IntlConstruction.registered _,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

structure Run (h : Store) (i : ObjectId) (ready : Store) (j : ObjectId)
    (s : Text) (values : Payload) (endState : Store) : Prop where
  constructed : Proper .plural .omitted h i ready
  optionsRead : EmptyOptions.Clean .plural ready
  method : Get calls (options ready) i (key "resolvedOptions") (.object i) 2
    (.normal (.object 12),options ready)
  used : ∀ old, resolve old ready i s values = some (.normal j,endState)
  fresh : (options ready).node j = none
  returned : endState.node j = some (record s values)

theorem firstRun (s left) : Run frame 21 allocated 23 s left (first s left) := by
  refine ⟨properInstance,EmptyOptions.clean (by decide) _,get_iff.mpr rfl,?_,
    Heap.allocate_fresh (options allocated) (record s left),Heap.node_allocate (options allocated) _⟩
  intro old
  rw [resolve,Intl.accepts (initialized_here old _ .plural)]
  rfl

theorem secondRun (s left right) :
    Run (first s left) 24 (second s left) 26 s right (after s left right) := by
  refine ⟨proper (secondChosen _ _) rfl,EmptyOptions.clean (by decide) _,get_iff.mpr rfl,?_,
    Heap.allocate_fresh (options (second s left)) (record s right),Heap.node_allocate (options (second s left)) _⟩
  intro old
  rw [resolve,Intl.accepts (initialized_here old _ .plural)]
  rfl

structure Executed (s : Text) (left right : Payload) : Prop where
  one : Run frame 21 allocated 23 s left (first s left)
  two : Run (first s left) 24 (second s left) 26 s right (after s left right)
  identity : Objects.Value.object 26 ≠ .object 23
  retained : (after s left right).node 23 = some (record s left)
  read : ∀ p : Probe, ∀ v, p.expects s = some v →
    Get calls (after s left right) 23 (Options.field p.name) (.object 23) 1
      (.normal v,after s left right)
  checked : ∃ t, Checked 23 (asProbes (after s left right)) (requests s order) t ∧
    t.node 26 = some (record s right)

theorem executed {s : Text} (ordinary : Default s) (left right) : Executed s left right := by
  have a := firstRun s left
  have b := secondRun s left right
  have saved : (after s left right).node 23 = some (record s left) :=
    Heap.allocate_preserves (Heap.allocate_preserves (Heap.allocate_preserves a.returned _) _) _
  obtain ⟨t,probed⟩ := checked (h:=asProbes (after s left right)) (i:=23) saved (distinct s) (matchesRecord ordinary left order)
  have unaffected : t.node 26 = some (record s right) :=
    (probed.preserved (j:=26) (by decide)).trans b.returned
  refine ⟨a,b,by decide,saved,?_,t,probed,unaffected⟩
  intro p v ok
  have desc := shape s left p
  rw [ok] at desc
  exact ⟨some ⟨23,.fresh v⟩,.own saved desc,.data⟩

end JsProof.Test262.IntlPluralProperties
