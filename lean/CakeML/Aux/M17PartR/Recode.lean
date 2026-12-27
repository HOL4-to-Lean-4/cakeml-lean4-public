import CakeML.Aux.M17PartR.Growth
noncomputable section
namespace Aux.M17PartR
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise)
open backendProps (option_le)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {α β γ : Type}

def recode (s : state α γ) (t : state β γ) : state β γ :=
  ⟨s.locals, s.locals_size, s.stack, s.stack_max, s.stack_frame_sizes, s.global,
   s.handler, s.refs, t.compile, s.clock, s.arch_width, s.code, s.ffi, s.space, s.tstamps,
   s.limits, s.safe_for_space, s.peak_heap_length, t.compile_oracle, s.ptr_eq_oracle⟩

def recodeResult (t : state β γ) : result (v × state α γ) v → result (v × state β γ) v
  | Rval (x, s) => Rval (x, recode s t)
  | Rerr e => Rerr e

theorem recode_eq {s : state α γ} {t : state β γ}
    (h : s.locals = t.locals ∧
      s.locals_size = t.locals_size ∧
      s.stack = t.stack ∧
      s.stack_max = t.stack_max ∧
      s.stack_frame_sizes = t.stack_frame_sizes ∧
      s.global = t.global ∧
      s.handler = t.handler ∧
      s.refs = t.refs ∧
      s.clock = t.clock ∧
      s.arch_width = t.arch_width ∧
      s.code = t.code ∧
      s.ffi = t.ffi ∧
      s.space = t.space ∧
      s.tstamps = t.tstamps ∧
      s.limits = t.limits ∧
      s.safe_for_space = t.safe_for_space ∧
      s.peak_heap_length = t.peak_heap_length ∧
      s.ptr_eq_oracle = t.ptr_eq_oracle) :
    t = recode s t := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q,r,u⟩ := h
  unfold recode
  rw [a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q,r,u]


theorem aux_recode (op : closLang.op) (vs : List v) (s : state α γ) (t : state β γ) :
    do_app_aux op vs (recode s t) = recodeResult t (do_app_aux op vs s) := by
  unfold do_app_aux with_fresh_ts
  dsimp only [recode]
  repeat' first | rfl | split



end Aux.M17PartR
