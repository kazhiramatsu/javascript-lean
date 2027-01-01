import FlowObjectEffect

/-!
Small observations used by source profiles. A script may require a normal
result at one position and inspect an exception at another. Keep that
choice in the caller. The underlying operator retains both exits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ObjectEffect

variable {S Q R A B : Type} {sys : System (Objects.Heap S) Q R}
  {h t : Objects.Heap S} {a : A} {b : B}

def normal (x : Code S Q R A) (k : A → Plan (Objects.Heap S) Q R B) :
    Plan (Objects.Heap S) Q R B :=
  x.bind fun
    | .normal value => k value
    | _ => .blocked "expected a normal result"

theorem normal_iff {x : Code S Q R A} {k : A → Plan (Objects.Heap S) Q R B} :
    Runs sys (normal x k) h b t ↔
      ∃ value u, Runs sys x h (.normal value) u ∧ Runs sys (k value) u b t := by
  rw [normal,Runs.bind_iff]
  constructor
  · rintro ⟨result,u,step,rest⟩
    cases result with
    | normal v => exact ⟨v,u,step,rest⟩
    | _ => cases rest
  · rintro ⟨_,_,step,rest⟩; exact ⟨_,_,step,rest⟩

def require (ok : Bool) : Plan (Objects.Heap S) Q R Unit :=
  if ok then .done () else .blocked "failed script observation"

theorem require_iff {ok : Bool} : Runs sys (require ok) h () t ↔ ok = true ∧ h = t := by
  cases ok with
  | false => exact ⟨fun h => (by cases h),fun ⟨bad,_⟩ => by cases bad⟩
  | true => exact Runs.done_iff.trans ⟨fun h => ⟨rfl,h.2⟩,fun h => ⟨rfl,h.2⟩⟩

def inspect (f : Objects.Heap S → Bool) : Plan (Objects.Heap S) Q R Unit :=
  .read fun h => require (f h)

theorem inspect_iff {f : Objects.Heap S → Bool} :
    Runs sys (inspect f) h () t ↔ f h = true ∧ h = t :=
  Runs.read_iff.trans require_iff

def prepare (f : Objects.Heap S → Option (Objects.Heap S)) :
    Plan (Objects.Heap S) Q R Unit :=
  .action (fun h => (f h).map (fun u => ((),u))) "unsupported setup"

theorem prepare_iff {f : Objects.Heap S → Option (Objects.Heap S)} :
    Runs sys (prepare f) h () t ↔ f h = some t := by
  rw [prepare,Runs.action_iff]
  cases f h with
  | none => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | some u => rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq,
      and_iff_right rfl]

end JsProof.Flow.ObjectEffect
