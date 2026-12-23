import CakeML.Compiler.Inference.InferCv

noncomputable section
open Classical
namespace wordShiftTypeCheck
open HOL basis_cv source_cv typeSystem infer_cv «namespace»

set_option maxRecDepth 10000
/- HOL4: ∀v0 v1 v2.
    from_typeSystem_typeSystem_type_env (type_env v0 v1 v2) =
    cv$Pair
      (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
         (from_pair cv$Num from_typeSystem_typeSystem_t) v0)
      (cv$Pair
         (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
            (from_pair (from_list from_mlstring_mlstring_mlstring)
               (from_pair (from_list from_typeSystem_typeSystem_t) cv$Num)) v1)
         (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
            (from_pair (from_list from_mlstring_mlstring_mlstring) from_typeSystem_typeSystem_t) v2)) -/
def from_typeSystem_typeSystem_type_env : type_env → cv
  | ⟨v0,v1,v2⟩ => cv.Pair (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring (from_pair cv.Num from_typeSystem_typeSystem_t) v0) (cv.Pair (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring (from_pair (from_list from_mlstring_mlstring_mlstring) (from_pair (from_list from_typeSystem_typeSystem_t) cv.Num)) v1) (from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring (from_pair (from_list from_mlstring_mlstring_mlstring) from_typeSystem_typeSystem_t) v2))
/- HOL4: ∀v. to_typeSystem_type_env v =
      type_env
        (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring (to_pair cv$c2n to_typeSystem_t) (cv_fst v))
        (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring
           (to_pair (to_list to_mlstring_mlstring) (to_pair (to_list to_typeSystem_t) cv$c2n)) (cv_fst (cv_snd v)))
        (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring
           (to_pair (to_list to_mlstring_mlstring) to_typeSystem_t) (cv_snd (cv_snd v))) -/
def to_typeSystem_type_env (v : cv) : type_env :=
  type_env.mk (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring (to_pair c2n to_typeSystem_t) (cv_fst v)) (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring (to_pair (to_list to_mlstring_mlstring) (to_pair (to_list to_typeSystem_t) c2n)) (cv_fst (cv_snd v))) (to_namespace_namespace to_mlstring_mlstring to_mlstring_mlstring (to_pair (to_list to_mlstring_mlstring) to_typeSystem_t) (cv_snd (cv_snd v)))
/- HOL4: ∀cv_t. cv_Tlist cv_t = cv$Pair (cv$Num 2) (cv$Pair (cv$Pair cv_t (cv$Num 0)) (cv$Num 6)) -/
def cv_Tlist (cv_t : cv) : cv :=
  (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Pair cv_t (HOL.cv.Num 0)) (HOL.cv.Num 6)))

/- HOL4: ∀cv_v. cv_recordtype.type_env.seldef.t cv_v = cv_if (cv_ispair cv_v) (cv_snd (cv_snd cv_v)) (cv$Num 0) -/
def cv_recordtype.type_env.seldef.t (cv_v : cv) : cv :=
  (cv_if (cv_ispair cv_v) (cv_snd (cv_snd cv_v)) (HOL.cv.Num 0))

/- HOL4: ∀cv_v. cv_recordtype.type_env.seldef.c cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_recordtype.type_env.seldef.c (cv_v : cv) : cv :=
  (cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (HOL.cv.Num 0))

/- HOL4: ∀cv. cv_nsEmpty cv = cv$Pair (cv$Num 0) (cv$Num 0) -/
def cv_nsEmpty (cv : cv) : HOL.cv :=
  (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))

/- HOL4: ∀cv.
    cv_prim_tenv cv =
    cv$Pair (cv_nsEmpty (cv$Num 0))
      (cv$Pair
         (cv_alist_to_ns
            (cv_REVERSE
               (cv$Pair
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 66)
                           (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0))))))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 3))))
                  (cv$Pair
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 67) (cv$Pair (cv$Num 104) (cv$Pair (cv$Num 114) (cv$Num 0)))))
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 3))))
                     (cv$Pair
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))
                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 3))))
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 83)
                                    (cv$Pair (cv$Num 117)
                                       (cv$Pair (cv$Num 98)
                                          (cv$Pair (cv$Num 115)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 114)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))
                              (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 3))))
                           (cv$Pair
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 70)
                                       (cv$Pair (cv$Num 97)
                                          (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1))))
                              (cv$Pair
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 84)
                                          (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1))))
                                 (cv$Pair
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 91) (cv$Pair (cv$Num 93) (cv$Num 0))))
                                       (cv$Pair
                                          (cv$Pair
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0))))
                                             (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 6))))
                                    (cv$Pair
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 58) (cv$Num 0))))
                                          (cv$Pair
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0)))) (cv$Num 0))
                                             (cv$Pair
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0)))))
                                                   (cv$Pair
                                                      (cv_Tlist
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0))))))
                                                      (cv$Num 0))) (cv$Num 6)))) (cv$Num 0)))))))))))
         (cv_alist_to_ns
            (cv_REVERSE
               (cv$Pair
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 97)
                           (cv$Pair (cv$Num 114)
                              (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 121) (cv$Num 0)))))))
                     (cv$Pair
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0)))) (cv$Num 0))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0)))))
                                 (cv$Num 0)) (cv$Num 0)))))
                  (cv$Pair
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 98)
                              (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 108) (cv$Num 0))))))
                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1)))))
                     (cv$Pair
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 99)
                                 (cv$Pair (cv$Num 104) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Num 0))))))
                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 2)))))
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 100)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 117)
                                          (cv$Pair (cv$Num 98) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                              (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 14)))))
                           (cv$Pair
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 120) (cv$Pair (cv$Num 110) (cv$Num 0)))))
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 3)))))
                              (cv$Pair
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 5)))))
                                 (cv$Pair
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 108)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0))))))
                                       (cv$Pair
                                          (cv$Pair
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0))))
                                             (cv$Num 0))
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0)))))
                                                   (cv$Num 0)) (cv$Num 6)))))
                                    (cv$Pair
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 102) (cv$Num 0)))))
                                          (cv$Pair
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0)))) (cv$Num 0))
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0)))))
                                                      (cv$Num 0)) (cv$Num 7)))))
                                       (cv$Pair
                                          (cv$Pair
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 115)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 114)
                                                         (cv$Pair (cv$Num 105)
                                                            (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 103) (cv$Num 0))))))))
                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 8)))))
                                          (cv$Pair
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 117)
                                                      (cv$Pair (cv$Num 110)
                                                         (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))
                                                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 9)))))
                                             (cv$Pair
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 118)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 99)
                                                               (cv$Pair (cv$Num 116)
                                                                  (cv$Pair (cv$Num 111)
                                                                     (cv$Pair (cv$Num 114) (cv$Num 0))))))))
                                                   (cv$Pair
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 39) (cv$Pair (cv$Num 97) (cv$Num 0))))
                                                         (cv$Num 0))
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 39)
                                                                        (cv$Pair (cv$Num 97) (cv$Num 0))))) (cv$Num 0))
                                                            (cv$Num 10)))))
                                                (cv$Pair
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 119)
                                                            (cv$Pair (cv$Num 111)
                                                               (cv$Pair (cv$Num 114)
                                                                  (cv$Pair (cv$Num 100)
                                                                     (cv$Pair (cv$Num 54)
                                                                        (cv$Pair (cv$Num 52) (cv$Num 0))))))))
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 11)))))
                                                   (cv$Pair
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 119)
                                                               (cv$Pair (cv$Num 111)
                                                                  (cv$Pair (cv$Num 114)
                                                                     (cv$Pair (cv$Num 100)
                                                                        (cv$Pair (cv$Num 56) (cv$Num 0)))))))
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 12)))))
                                                      (cv$Pair
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 119)
                                                                  (cv$Pair (cv$Num 111)
                                                                     (cv$Pair (cv$Num 114)
                                                                        (cv$Pair (cv$Num 100)
                                                                           (cv$Pair (cv$Num 56)
                                                                              (cv$Pair (cv$Num 97)
                                                                                 (cv$Pair (cv$Num 114)
                                                                                    (cv$Pair (cv$Num 114)
                                                                                       (cv$Pair (cv$Num 97)
                                                                                          (cv$Pair (cv$Num 121)
                                                                                             (cv$Num 0))))))))))))
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 13)))))
                                                         (cv$Num 0)))))))))))))))))) -/
def cv_prim_tenv (cv : cv) : HOL.cv :=
  (HOL.cv.Pair (cv_nsEmpty (HOL.cv.Num 0)) (HOL.cv.Pair (cv_alist_to_ns (cv_REVERSE (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 66) (HOL.cv.Pair (HOL.cv.Num 105) (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Pair (HOL.cv.Num 100) (HOL.cv.Num 0)))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3)))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 67) (HOL.cv.Pair (HOL.cv.Num 104) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Num 0))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3)))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 68) (HOL.cv.Pair (HOL.cv.Num 105) (HOL.cv.Pair (HOL.cv.Num 118) (HOL.cv.Num 0))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3)))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 83) (HOL.cv.Pair (HOL.cv.Num 117) (HOL.cv.Pair (HOL.cv.Num 98) (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Pair (HOL.cv.Num 99) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 105) (HOL.cv.Pair (HOL.cv.Num 112) (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Num 0))))))))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3)))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 70) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Pair (HOL.cv.Num 108) (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Num 0))))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 84) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 117) (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Num 0)))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1)))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 91) (HOL.cv.Pair (HOL.cv.Num 93) (HOL.cv.Num 0)))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0)))) (HOL.cv.Num 0)) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 6)))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 58) (HOL.cv.Pair (HOL.cv.Num 58) (HOL.cv.Num 0)))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0)))) (HOL.cv.Num 0)) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0))))) (HOL.cv.Pair (cv_Tlist (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0)))))) (HOL.cv.Num 0))) (HOL.cv.Num 6)))) (HOL.cv.Num 0))))))))))) (cv_alist_to_ns (cv_REVERSE (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Pair (HOL.cv.Num 121) (HOL.cv.Num 0))))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0)))) (HOL.cv.Num 0)) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0))))) (HOL.cv.Num 0)) (HOL.cv.Num 0))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 98) (HOL.cv.Pair (HOL.cv.Num 111) (HOL.cv.Pair (HOL.cv.Num 111) (HOL.cv.Pair (HOL.cv.Num 108) (HOL.cv.Num 0)))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 1))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 99) (HOL.cv.Pair (HOL.cv.Num 104) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Num 0)))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 2))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 100) (HOL.cv.Pair (HOL.cv.Num 111) (HOL.cv.Pair (HOL.cv.Num 117) (HOL.cv.Pair (HOL.cv.Num 98) (HOL.cv.Pair (HOL.cv.Num 108) (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Num 0)))))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 14))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Pair (HOL.cv.Num 120) (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Num 0))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 3))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 105) (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Num 0))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 5))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 108) (HOL.cv.Pair (HOL.cv.Num 105) (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Num 0)))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0)))) (HOL.cv.Num 0)) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0))))) (HOL.cv.Num 0)) (HOL.cv.Num 6))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Pair (HOL.cv.Num 102) (HOL.cv.Num 0))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0)))) (HOL.cv.Num 0)) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0))))) (HOL.cv.Num 0)) (HOL.cv.Num 7))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 115) (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 105) (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Pair (HOL.cv.Num 103) (HOL.cv.Num 0)))))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 8))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 117) (HOL.cv.Pair (HOL.cv.Num 110) (HOL.cv.Pair (HOL.cv.Num 105) (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Num 0)))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 9))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 118) (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Pair (HOL.cv.Num 99) (HOL.cv.Pair (HOL.cv.Num 116) (HOL.cv.Pair (HOL.cv.Num 111) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Num 0)))))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0)))) (HOL.cv.Num 0)) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 39) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Num 0))))) (HOL.cv.Num 0)) (HOL.cv.Num 10))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 119) (HOL.cv.Pair (HOL.cv.Num 111) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 100) (HOL.cv.Pair (HOL.cv.Num 54) (HOL.cv.Pair (HOL.cv.Num 52) (HOL.cv.Num 0)))))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 11))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 119) (HOL.cv.Pair (HOL.cv.Num 111) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 100) (HOL.cv.Pair (HOL.cv.Num 56) (HOL.cv.Num 0))))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 12))))) (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 119) (HOL.cv.Pair (HOL.cv.Num 111) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 100) (HOL.cv.Pair (HOL.cv.Num 56) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 114) (HOL.cv.Pair (HOL.cv.Num 97) (HOL.cv.Pair (HOL.cv.Num 121) (HOL.cv.Num 0)))))))))))) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 13))))) (HOL.cv.Num 0)))))))))))))))))))

/- HOL4: ∀cv.
    cv_init_config cv =
    cv$Pair (cv_nsEmpty (cv$Num 0))
      (cv$Pair (cv_recordtype.type_env.seldef.c (cv_prim_tenv (cv$Num 0)))
         (cv_recordtype.type_env.seldef.t (cv_prim_tenv (cv$Num 0)))) -/
def cv_init_config (cv : cv) : HOL.cv :=
  (HOL.cv.Pair (cv_nsEmpty (HOL.cv.Num 0)) (HOL.cv.Pair (cv_recordtype.type_env.seldef.c (cv_prim_tenv (HOL.cv.Num 0))) (cv_recordtype.type_env.seldef.t (cv_prim_tenv (HOL.cv.Num 0)))))


end wordShiftTypeCheck
namespace wordShiftTypeCheck
open HOL basis_cv source_cv typeSystem infer_cv «namespace»

/- HOL4: from_typeSystem_typeSystem_t (Tlist t) = cv_Tlist (from_typeSystem_typeSystem_t t) -/
theorem cv_Tlist_thm : ∀ t, from_typeSystem_typeSystem_t (Tlist t) =
    cv_Tlist (from_typeSystem_typeSystem_t t) := by
  intro t
  rfl

/- HOL4: from_infer_infer_inf_env init_config = cv_init_config (cv$Num 0) -/
theorem cv_init_config_thm : from_infer_infer_inf_env infer.init_config =
    cv_init_config (HOL.cv.Num 0) := by
  unfold from_infer_infer_inf_env infer.init_config cv_init_config
  simp only [nsEmpty, from_namespace_namespace_namespace,
    from_namespace_namespace_namespace___1, from_namespace_namespace_namespace___2,
    from_list]
  have hc : from_namespace_namespace_namespace from_mlstring_mlstring_mlstring
      from_mlstring_mlstring_mlstring
      (from_pair (from_list from_mlstring_mlstring_mlstring)
        (from_pair (from_list from_typeSystem_typeSystem_t) cv.Num)) primTypes.prim_tenv.c =
      cv_recordtype.type_env.seldef.c
        (from_typeSystem_typeSystem_type_env primTypes.prim_tenv) := by
    simp [from_typeSystem_typeSystem_type_env, cv_recordtype.type_env.seldef.c,
      cv_if, c2b, cv_ispair, cv_fst, cv_snd]
  have ht : from_namespace_namespace_namespace from_mlstring_mlstring_mlstring
      from_mlstring_mlstring_mlstring
      (from_pair (from_list from_mlstring_mlstring_mlstring) from_typeSystem_typeSystem_t)
      primTypes.prim_tenv.t =
      cv_recordtype.type_env.seldef.t
        (from_typeSystem_typeSystem_type_env primTypes.prim_tenv) := by
    simp [from_typeSystem_typeSystem_type_env, cv_recordtype.type_env.seldef.t,
      cv_if, c2b, cv_ispair, cv_fst, cv_snd]
  have h : from_typeSystem_typeSystem_type_env primTypes.prim_tenv =
      cv_prim_tenv (HOL.cv.Num 0) := by rfl
  rw [hc, ht, h]
  rfl

/- HOL4: from_namespace_namespace_namespace f_a f_b f_c nsEmpty = cv_nsEmpty (cv$Num 0) -/
theorem cv_nsEmpty_thm {α β γ : Type} (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) :
    from_namespace_namespace_namespace f_a f_b f_c (nsEmpty : «namespace» α β γ) =
      cv_nsEmpty (HOL.cv.Num 0) := by
  rfl

/- HOL4: from_typeSystem_typeSystem_type_env prim_tenv = cv_prim_tenv (cv$Num 0) -/
theorem cv_prim_tenv_thm : from_typeSystem_typeSystem_type_env primTypes.prim_tenv =
    cv_prim_tenv (HOL.cv.Num 0) := by
  rfl

/- HOL4: from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
  (from_pair (from_list from_mlstring_mlstring_mlstring) (from_pair (from_list from_typeSystem_typeSystem_t) cv$Num))
  v.c = cv_recordtype.type_env.seldef.c (from_typeSystem_typeSystem_type_env v) -/
theorem cv_recordtype_type_env_seldef_c_thm (v : type_env) :
    from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
      (from_pair (from_list from_mlstring_mlstring_mlstring)
        (from_pair (from_list from_typeSystem_typeSystem_t) cv.Num)) v.c =
      cv_recordtype.type_env.seldef.c (from_typeSystem_typeSystem_type_env v) := by
  simp [from_typeSystem_typeSystem_type_env, from_namespace_namespace_namespace,
    from_namespace_namespace_namespace___1, from_namespace_namespace_namespace___2,
    from_pair, cv_recordtype.type_env.seldef.c, cv_if, cv_ispair, cv_fst, cv_snd, c2b]

/- HOL4: from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
  (from_pair (from_list from_mlstring_mlstring_mlstring) from_typeSystem_typeSystem_t) v.t =
cv_recordtype.type_env.seldef.t (from_typeSystem_typeSystem_type_env v) -/
theorem cv_recordtype_type_env_seldef_t_thm (v : type_env) :
    from_namespace_namespace_namespace from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring
      (from_pair (from_list from_mlstring_mlstring_mlstring) from_typeSystem_typeSystem_t) v.t =
      cv_recordtype.type_env.seldef.t (from_typeSystem_typeSystem_type_env v) := by
  simp [from_typeSystem_typeSystem_type_env, from_namespace_namespace_namespace,
    from_namespace_namespace_namespace___1, from_namespace_namespace_namespace___2,
    from_pair, cv_recordtype.type_env.seldef.t, cv_if, cv_ispair, cv_fst, cv_snd, c2b]

end wordShiftTypeCheck
