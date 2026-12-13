
    
    



select order_id
from (select * from `flowtract-fixture`.`mart`.`orders_merge_columns` where false limit 0)
where order_id is null


