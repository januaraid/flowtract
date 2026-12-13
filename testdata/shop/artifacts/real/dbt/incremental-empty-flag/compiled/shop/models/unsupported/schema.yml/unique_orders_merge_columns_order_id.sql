
    
    

with dbt_test__target as (

  select order_id as unique_field
  from (select * from `flowtract-fixture`.`mart`.`orders_merge_columns` where false limit 0)
  where order_id is not null

)

select
    unique_field,
    count(*) as n_records

from dbt_test__target
group by unique_field
having count(*) > 1


