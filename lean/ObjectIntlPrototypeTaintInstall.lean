import ObjectDefineOwn
import ObjectIntlOptions

/-!
testIntl.js taintProperties expands each spelling into five distinct
forms for these scripts. Prove installation for arbitrary finite spelling
lists, including repeats, since each previous accessor is configurable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PrototypeTaint
open Options (field)
open Properties (Fields Allowed Applied install install_own)

def adapt (key : String) := [key,"__" ++ key,"_" ++ key,key ++ "_",key ++ "__"]
def expanded (ks : List String) := ks.flatMap adapt
def slots (ks : List String) := (expanded ks).map field

def fields (i : ObjectId) : Fields :=
  {setter:=some (some i),enumerable:=some false,configurable:=some true}
def trap (i : ObjectId) : Descriptor := .accessor none (some i) false true

structure Shape (o : Object) : Prop where
  parent : o.prototype = none
  openObject : o.extensible = true
  only : ∀ key d, o.own key = some d → ∃ i, d = trap i

theorem blank : Shape {} := ⟨rfl,rfl,fun _ _ h => by cases h⟩

theorem applied {o : Object} (ok : Shape o) (key : Key) (i : ObjectId) :
    Applied o key (fields i) (install o key (trap i)) := by
  refine ⟨trap i,?_,rfl⟩
  unfold Properties.Allowed
  refine ⟨rfl,?_⟩
  cases prior : o.own key with
  | none => exact ⟨ok.openObject,rfl⟩
  | some d =>
    obtain ⟨j,rfl⟩ := ok.only key d prior
    exact ⟨Or.inl rfl,rfl⟩

theorem changed {o} (ok : Shape o) (k i) : Shape (install o k (trap i)) := by
  have frame := (applied ok k i).frame
  refine ⟨frame.1.trans ok.parent,frame.2.1.trans ok.openObject,?_⟩
  intro key d hit
  by_cases same : key = k
  · subst key
    rw [install_own] at hit
    exact ⟨i,(Option.some.inj hit).symm⟩
  · rw [frame.2.2 _ same] at hit
    exact ok.only _ _ hit

def extend (o : Object) (i : ObjectId) (k : Key) := install o k (trap i)
def place : Object → ObjectId → List Key → Object
  | o,_,[] => o
  | o,i,k::ks => place (extend o i k) (i+1) ks

inductive Defined : Object → ObjectId → List Key → Object → Prop where
  | nil : Defined o i [] o
  | next : Applied o k (fields i) u → u.own k = some (trap i) →
    Defined u (i+1) ks t → Defined o i (k::ks) t

structure Completed (o : Object) (i : ObjectId) (ks : List Key) (t : Object) : Prop where
  order : Defined o i ks t
  output : Shape t
  inherited : ∀ k ∈ ks, ∃ j, t.own k = some (trap j)
  absent : ∀ k, k ∉ ks → t.own k = o.own k

theorem completed {o : Object} (ok : Shape o) (i : ObjectId) (ks : List Key) :
    Completed o i ks (place o i ks) := by
  induction ks generalizing o i with
  | nil => exact ⟨.nil,ok,(by intro k mem;cases mem),fun _ _ => rfl⟩
  | cons k ks ih =>
    have define := applied ok k i
    have next := ih (changed ok k i) (i+1)
    refine ⟨.next define (install_own ..) next.order,next.output,?_,?_⟩
    · intro q mem
      by_cases tail : q ∈ ks
      · exact next.inherited q tail
      · have same := (List.mem_cons.mp mem).resolve_right tail
        subst q
        exact ⟨i,(next.absent k tail).trans (install_own ..)⟩
    · intro q missing
      exact (next.absent q (fun mem => missing (.tail _ mem))).trans
        (define.frame.2.2 q (fun eq => missing (List.mem_cons.mpr (.inl eq))))

def root (ks : List String) := place {} 3 (slots ks)

theorem installed (ks : List String) : Completed {} 3 (slots ks) (root ks) :=
  completed blank _ _

theorem original {k ks} (mem : k ∈ ks) : field k ∈ slots ks := by
  induction mem with
  | head => exact .head _
  | tail _ _ ih =>
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ ih))))

end JsProof.Objects.Intl.PrototypeTaint
