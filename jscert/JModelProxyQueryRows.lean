import JModelProxyQueryClient

/-! Compare array entries by running both reads on a single heap.
The next index is enabled only after the previous pair succeeded. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.QueryView
open Objects (Heap ObjectId Outcome Key)
open Objects.Proxies.Presence (keyValue)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Test262.ProxyForward (trapId handlerId targetId)
open Test262.ProxyQuery (Section Program Query Origin Memory Trap View Wanted realm view original)
open Test262.GeneratorMeta (num flag)
open ProxyTransit (V Code Fixed named)
variable {s : Section} {v : View} {h t : Memory} {k : Key} {a : V}
open Test262.ProxyQuery (pair Items)
open Objects.Assign (indexKey lengthKey)
abbrev Step := Flow.Linear.Code Memory Unit

def requireValue (p : Code Unit V) (x : V) : Step :=
  p.bind fun
    | .normal y => Flow.Linear.insist (Test262.Properties.same y x) (.done ())
    | _ => .blocked "abrupt get"

theorem required (p : Code Unit V) (x) :
    Runs machine (requireValue p x) h () t ↔ Runs machine p h (.normal x) t := by
  rw [requireValue,Runs.bind_iff]
  constructor
  · rintro ⟨answer,u,got,done⟩
    cases answer with
    | normal y =>
      change Runs machine (Flow.Linear.insist (Test262.Properties.same y x) (.done ())) u () t at done
      rw [Flow.Linear.insist] at done
      cases eq : Test262.Properties.same y x <;> rw [eq] at done <;> cases done
      cases (Test262.Properties.same_iff y x).mp eq
      exact got
    | _ => cases done
  · intro run
    refine ⟨_,_,run,?_⟩
    change Runs machine (Flow.Linear.insist (Test262.Properties.same x x) (.done ())) t () t
    rw [Flow.Linear.insist,(Test262.Properties.same_iff x x).mpr rfl]
    exact .done

def row (s : Section) (k : Key) (x : V) (rest : Step) : Step :=
  (requireValue (get s (original s) k) x).bind fun _ =>
  (requireValue (get s (view s .direct) k) x).bind fun _ => rest

theorem compared (s : Section) (k x rest) :
    Runs machine (row s k x rest) (realm s) () t ↔
      pair s k x ∧ Runs machine rest (realm s) () t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,first,last⟩
    have left := (required _ _).mp first
    cases get_kept (actual s) k left
    obtain ⟨_,v,second,done⟩ := Runs.bind_iff.mp last
    have right := (required _ _).mp second
    cases get_kept (origin s .direct) k right
    exact ⟨⟨(reads (actual s) k (.actual x)).mp left,
      (reads (origin s .direct) k (.actual x)).mp right⟩,done⟩
  · rintro ⟨⟨left,right⟩,done⟩
    have one := (reads (actual s) k (.actual x)).mpr left
    have two := (reads (origin s .direct) k (.actual x)).mpr right
    exact ⟨_,_,(required _ _).mpr one,Runs.bind_iff.mpr ⟨_,_,(required _ _).mpr two,done⟩⟩

def rows (s : Section) (i : Nat) : List Nat → Step
  | [] => .done ()
  | n::ns => row s (indexKey i) (num n) (rows s (i+1) ns)

theorem indexed (s : Section) (i ns) :
    Runs machine (rows s i ns) (realm s) () t ↔ Items s i ns ∧ t = realm s := by
  induction ns generalizing i with
  | nil =>
    rw [rows,Runs.done_iff,Items]
    exact ⟨fun h => ⟨.intro,h.2.symm⟩,fun h => ⟨rfl,h.2.symm⟩⟩
  | cons n ns ih =>
    rw [rows,compared,ih,Items,and_assoc]

def compare (s : Section) (ns : List Nat) : Step :=
  row s lengthKey (num ns.length) (rows s 0 ns)

theorem compared_all (s : Section) (ns) :
    Runs machine (compare s ns) (realm s) () t ↔
      pair s lengthKey (num ns.length) ∧ Items s 0 ns ∧ t = realm s := by
  rw [compare,compared,indexed]

end JsProof.JSCert.Registered.QueryView
