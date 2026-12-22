import CakeML.Basis.AstSexpProg
import CakeML.Aux.M7PartC.Heap

noncomputable section
namespace Aux.M7PartC
open HOL mlstring ast «namespace» semanticPrimitives ml_prog evaluate evaluateProps
open AstProg AstSexpProg Aux.Programs
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
variable {φ : Type} {s t : state φ} {e a : sem_env v} {ds : List dec}

theorem declNext {d : dec} {u : state φ} {b : sem_env v}
    (h : Decls e s ds a t) (hd : Decls (merge_env a e) t [d] b u) :
    Decls e s (ds ++ [d]) (merge_env b a) u :=
  (Decls_APPEND ..).mpr ⟨a,b,t,h,hd,rfl⟩

theorem declFun {f n : mlstring} {body : exp} {l : locs} :
    Decls e s [Dlet l (Pvar f) (Fun n body)] (write f (Closure e n body) empty_env) s := by
  refine (Decls_Dlet ..).mpr ⟨?_,_,⟨rfl,0,0,evaluate.eq_8 _ _ _ _⟩,rfl⟩
  rw [no_ptr_eq]; trivial

theorem declRec {fs : List (varN × varN × exp)} {l : locs}
    (h : ALL_DISTINCT (MAP Prod.fst fs)) :
    Decls e s [Dletrec l fs] (write_rec fs e empty_env) s :=
  (Decls_Dletrec ..).mpr ⟨rfl,h,rfl⟩

theorem declStart (e : sem_env v) (s : state φ) : Decls e s [] empty_env s :=
  (Decls_NIL _ _ () () _ _).mpr ⟨rfl,rfl⟩

theorem astSexpDecls (s : state φ) :
    Decls (merge_env AstProg_env_37 init_env) s [dec_932]
      (write_mod (mlit "AstSexp") AstSexpProg_env_52 empty_env) s := by
  apply (Decls_Dmod ..).mpr
  refine ⟨s,AstSexpProg_env_52,?_,rfl,rfl⟩
  have h877 := declStart (merge_env AstProg_env_37 init_env) s
  have h878 := declNext (d := dec_878) h877 declFun
  have h879 := declNext (d := dec_879) h878 declFun
  have h880 := declNext (d := dec_880) h879 (declRec (⟨by simp,trivial⟩))
  have h881 := declNext (d := dec_881) h880 declFun
  have h882 := declNext (d := dec_882) h881 declFun
  have h883 := declNext (d := dec_883) h882 declFun
  have h884 := declNext (d := dec_884) h883 declFun
  have h885 := declNext (d := dec_885) h884 declFun
  have h886 := declNext (d := dec_886) h885 declFun
  have h887 := declNext (d := dec_887) h886 declFun
  have h888 := declNext (d := dec_888) h887 declFun
  have h889 := declNext (d := dec_889) h888 declFun
  have h890 := declNext (d := dec_890) h889 declFun
  have h891 := declNext (d := dec_891) h890 declFun
  have h892 := declNext (d := dec_892) h891 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h893 := declNext (d := dec_893) h892 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h894 := declNext (d := dec_894) h893 declFun
  have h895 := declNext (d := dec_895) h894 declFun
  have h896 := declNext (d := dec_896) h895 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h897 := declNext (d := dec_897) h896 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h898 := declNext (d := dec_898) h897 declFun
  have h899 := declNext (d := dec_899) h898 declFun
  have h900 := declNext (d := dec_900) h899 declFun
  have h901 := declNext (d := dec_901) h900 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h902 := declNext (d := dec_902) h901 declFun
  have h903 := declNext (d := dec_903) h902 declFun
  have h904 := declNext (d := dec_904) h903 declFun
  have h905 := declNext (d := dec_905) h904 declFun
  have h906 := declNext (d := dec_906) h905 declFun
  have h907 := declNext (d := dec_907) h906 declFun
  have h908 := declNext (d := dec_908) h907 (declRec (⟨by simp,trivial⟩))
  have h909 := declNext (d := dec_909) h908 declFun
  have h910 := declNext (d := dec_910) h909 declFun
  have h911 := declNext (d := dec_911) h910 declFun
  have h912 := declNext (d := dec_912) h911 declFun
  have h913 := declNext (d := dec_913) h912 declFun
  have h914 := declNext (d := dec_914) h913 declFun
  have h915 := declNext (d := dec_915) h914 declFun
  have h916 := declNext (d := dec_916) h915 declFun
  have h917 := declNext (d := dec_917) h916 declFun
  have h918 := declNext (d := dec_918) h917 declFun
  have h919 := declNext (d := dec_919) h918 declFun
  have h920 := declNext (d := dec_920) h919 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h921 := declNext (d := dec_921) h920 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h922 := declNext (d := dec_922) h921 declFun
  have h923 := declNext (d := dec_923) h922 declFun
  have h924 := declNext (d := dec_924) h923 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h925 := declNext (d := dec_925) h924 (declRec (⟨by simp,trivial⟩))
  have h926 := declNext (d := dec_926) h925 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h927 := declNext (d := dec_927) h926 declFun
  have h928 := declNext (d := dec_928) h927 declFun
  have h929 := declNext (d := dec_929) h928 declFun
  have h930 := declNext (d := dec_930) h929 (declRec (by simp [MAP,ALL_DISTINCT]; repeat' first | constructor | (intro h; cases h)))
  have h931 := declNext (d := dec_931) h930 declFun
  exact h931

end Aux.M7PartC
