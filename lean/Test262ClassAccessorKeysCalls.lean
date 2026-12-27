import Test262ClassAccessorKeysExpression

/-!
Resolve the published C and the access site. Require the requested half
of an own accessor to be registered under its actual function identity.
The normal read and write outcomes below follow from ordinary [[Get]]
and [[Set]], including the receiver and argument vector.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

def Stage.classOf (s : Stage) (id : ObjectId) : Option ClassStatic.Kind :=
  (s.after.functions.find? (fun e => decide (e.id = id))).map ClassStatic.Entry.kind

def call (p : Program) (s : Stage) : Calls State := fun id _ args h =>
  match s.classOf id,args with
  | some .getter,[] => (.normal (literal p.getter.result),h)
  | some .setter,[v] => (.normal .undef,put h p.keys.slot v)
  | _,_ => (.typeError,h)

def targets (s : Stage) (site : Site) : Bool :=
  decide (ObjectBox.lookup s.heap "C" = some (.object s.cls.ctor)) &&
  (site.shared || decide (ObjectBox.read s.heap s.cls.ctor (key "prototype") =
    some (.object s.cls.prototype)))

def Site.selected (site : Site) (s : Stage) :=
  if site.shared then s.cls.ctor else s.cls.prototype

def Site.key (site : Site) : Key := .string site.label

def receiver (s : Stage) (site : Site) : Prop :=
  ObjectBox.lookup s.heap "C" = some (.object s.cls.ctor) ∧
  (site.shared = true ∨ ObjectBox.read s.heap s.cls.ctor (key "prototype") =
    some (.object s.cls.prototype))

def handle (s : Stage) (site : Site) (kind : ClassStatic.Kind) : Option ObjectId := do
  guard (targets s site)
  let o ← s.heap.node (site.selected s)
  let .accessor g b _ _ ← o.own site.key | none
  let choice := if kind = .getter then g else b
  let fn ← choice
  guard (decide (s.classOf fn = some kind))
  return fn

def Handled (s : Stage) (site : Site) (kind : ClassStatic.Kind) (fn : ObjectId) :=
  receiver s site ∧
  ∃ o g b e c, s.heap.node (site.selected s) = some o ∧
    o.own site.key = some (.accessor g b e c) ∧
    (if kind = .getter then g else b) = some fn ∧ s.classOf fn = some kind

variable {s : Stage} {site : Site} {kind : ClassStatic.Kind} {fn : ObjectId} {p : Program}

theorem targets_iff : targets s site = true ↔ receiver s site := by
  rw [targets,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq,
    receiver]

theorem handle_iff : handle s site kind = some fn ↔ Handled s site kind fn := by
  constructor
  · intro ok
    obtain ⟨_,subject,ok⟩ := unpack ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨d,own,ok⟩ := unpack ok
    cases d with
    | data _ _ _ _ => cases ok
    | accessor _ _ _ _ =>
      obtain ⟨_,picked,ok⟩ := unpack ok
      obtain ⟨_,guardedKind,done⟩ := unpack ok
      cases done
      exact ⟨targets_iff.mp (guarded subject),_,_,_,_,_,node,own,picked,
        of_decide_eq_true (guarded guardedKind)⟩
  · rintro ⟨base,_,_,_,_,_,node,own,picked,correct⟩
    exact repack (x := ()) (by rw [targets_iff.mpr base];rfl)
      (repack node (repack own (repack picked
        (repack (x := ()) (by rw [decide_eq_true correct];rfl) rfl))))

theorem Handled.found (step : Handled s site kind fn) :
    ∃ g b e c, Search s.heap (site.selected s) site.key s.heap.nodes.length
        (some ⟨site.selected s,.accessor g b e c⟩) ∧
      (if kind = .getter then g else b) = some fn ∧ s.classOf fn = some kind := by
  obtain ⟨_,_,_,_,e,c,node,own,pick,known⟩ := step
  refine ⟨_,_,e,c,?_,pick,known⟩
  cases size : s.heap.nodes.length with
  | zero =>
    have lt := Heap.node_lt node
    rw [size] at lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | succ n => exact .own node own

theorem Handled.get (p : Program) (step : Handled s site .getter fn) :
    Get (call p s) s.heap (site.selected s) site.key (.object (site.selected s))
      s.heap.nodes.length (.normal (literal p.getter.result),s.heap) := by
  obtain ⟨_,_,_,_,path,pick,known⟩ := step.found
  rw [ite_eq_left rfl] at pick
  subst_vars
  have ran : call p s fn (.object (site.selected s)) [] s.heap =
      (.normal (literal p.getter.result),s.heap) := by
    unfold call
    rw [known]
  rw [← ran]
  exact ⟨_,path,.getter⟩

theorem Handled.set (p : Program) (v : V) (step : Handled s site .setter fn) :
    Objects.Set (call p s) s.heap (site.selected s) site.key v (.object (site.selected s))
      s.heap.nodes.length (.normal true,put s.heap p.keys.slot v) := by
  obtain ⟨g,_,e,c,path,pick,known⟩ := step.found
  rw [ite_eq_right (by decide : ClassStatic.Kind.setter ≠ .getter)] at pick
  subst_vars
  have ran : call p s fn (.object (site.selected s)) [v] s.heap =
      (.normal .undef,put s.heap p.keys.slot v) := by
    unfold call
    rw [known]
  have via := Write.setter (g := g) (e := e) (c := c) (call := call p s) (k := site.key) (v := v) (this := .object (site.selected s)) (h := s.heap) (s := fn)
  rw [ran] at via
  exact ⟨_,path,via⟩
end JsProof.Test262.ClassAccessorKeys
