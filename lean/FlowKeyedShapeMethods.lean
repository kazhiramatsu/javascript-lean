import FlowKeyedShapeSnapshot

/-!
The detached species getter is called with a freshly allocated
receiver. A size getter cannot take this branch. A method alias
must refer to the actual inherited iterator function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedShapeComposition
open Values Objects Flow.Linear KeyedShape
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Brand Initial)
open KeyedTableComposition (expect)
open ObjectBox (World)
open KeyedGate (Trace)
variable {s : Site} {h t : World} {p : Pair} {d : Datum} {q : Probe} {a b : Claim}
  {x : Brand} {args : Initial} {expected writes : Bool} {i : ObjectId} {k : Key}
  {prog : KeyedShape.Program} {use : Helper} {strict : Bool}


variable {field : Text} {m : String}

def metadata (s : Site) (field : Text) (q : Probe) : Query.Op Unit :=
  (inspect realm s).bind fun p => verify p.heap s.fn (.string field) q

def named (s : Site) (d : Datum) : Query.Op Unit :=
  (inspect realm s).bind fun p => expect p.heap s.fn (key "name") (.primitive d)

theorem metadata_iff : Query.eval (metadata s field q) = some () ↔ Metadata s field q := by
  rw [metadata,bind_iff,Metadata]
  exact exists_congr fun _ => and_congr inspect_iff verify_iff

theorem metadata_complete (ok : Metadata s field q) : KeyedShape.metadata s field q = some () := by
  obtain ⟨_,seen,checked⟩ := ok
  exact repack (inspect_complete seen) (verify_complete checked)

theorem named_iff : Query.eval (named s d) = some () ↔ Named s d := by
  rw [named,bind_iff,Named]
  exact exists_congr fun _ => and_congr inspect_iff KeyedProbe.expect_iff

theorem named_complete (ok : Named s d) : KeyedShape.named s d = some () := by
  obtain ⟨_,seen,checked⟩ := ok
  exact repack (inspect_complete seen) (KeyedTable.verify_iff.mpr checked)

def aliasOf (x : Brand) (m : String) (q : Probe) : Query.Op Unit :=
  insist (!x.weak) <|
  let i := KeyedTable.proto x
  fetch (ObjectBox.read realm i iterator) fun v =>
  (expect realm i (key m) v).bind fun _ =>
  verify realm i iterator q

theorem aliased_complete (ok : Aliased x m q) : KeyedShape.aliasOf x m q = some () := by
  obtain ⟨strong,found,actual,seen⟩ := ok
  exact repack (x := ()) (by rw [strong];rfl) (repack (ClassBoxed.data_iff.mpr found)
    (repack (KeyedTable.verify_iff.mpr actual) (verify_complete seen)))

theorem alias_iff : Query.eval (aliasOf x m q) = some () ↔ Aliased x m q := by
  rw [aliasOf,Query.require_iff,Bool.not_eq_true']
  dsimp only
  rw [Query.lookup]
  constructor
  · rintro ⟨strong,rest⟩
    rw [KeyedShape.alias strong] at rest
    obtain ⟨eq,seen⟩ := (Query.then_iff ..).mp rest
    exact ⟨strong,ClassBoxed.data_iff.mp (KeyedShape.alias strong),
      KeyedProbe.expect_iff.mp eq,verify_iff.mp seen⟩
  · rintro ⟨strong,found,actual,seen⟩
    exact ⟨strong,repack (ClassBoxed.data_iff.mpr found)
      ((Query.then_iff ..).mpr ⟨KeyedProbe.expect_iff.mpr actual,verify_iff.mpr seen⟩)⟩

def invokeGetter (s : Site) (i : ObjectId) (p : Pair) : Query.Op Unit :=
  match speciesCall s.fn (.object i) [] p.heap with
  | (.normal v,_) => insist (decide (v = .object i)) (.done ())
  | _ => .blocked "getter did not return"

def returnThis (s : Site) : Query.Op Unit :=
  insist (decide (s.slot = .species)) <|
  let (i,t) := realm.allocate KeyedTable.object
  (inspect t s).bind fun p =>
  (expect p.heap s.fn (key "call") (.object KeyedTable.callId)).bind fun _ =>
  invokeGetter s i p

theorem return_iff : Query.eval (returnThis s) = some () ↔ Returns s := by
  rw [returnThis,Query.require_iff,decide_eq_true_eq]
  dsimp only
  rw [bind_iff]
  constructor
  · rintro ⟨kind,p,seen,tail⟩
    obtain ⟨found,_⟩ := (Query.then_iff ..).mp tail
    have made := inspect_iff.mp seen
    refine ⟨kind,_,_,p,rfl,made,KeyedProbe.expect_iff.mp found,?_⟩
    intro v
    rw [Site.fn,kind];exact species_returns made.strong v _
  · rintro ⟨kind,i,t,p,hit,made,found,all⟩
    cases hit
    refine ⟨kind,p,inspect_iff.mpr made,
      (Query.then_iff ..).mpr ⟨KeyedProbe.expect_iff.mpr found,?_⟩⟩
    rw [invokeGetter,all]
    exact (Query.require_iff ..).mpr ⟨decide_eq_true rfl,rfl⟩

theorem return_complete (ok : Returns s) : KeyedShape.returnThis s = some () := by
  obtain ⟨kind,i,t,p,hit,made,found,all⟩ := ok
  cases hit
  refine repack (x := ()) (by rw [decide_eq_true kind];rfl) (repack (inspect_complete made)
    (repack (KeyedTable.verify_iff.mpr found) ?_))
  rw [all]
  dsimp only
  rw [decide_eq_true rfl];rfl

end JsProof.Test262.KeyedShapeComposition
